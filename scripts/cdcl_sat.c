/* Fast MiniSat/Glucose-style CDCL SAT solver (DIMACS CNF on stdin).
 * Features:
 *   - 2-watched literals with blocker literals
 *   - 1-UIP conflict analysis with recursive clause minimization
 *   - VSIDS with binary heap + phase saving
 *   - LBD-aware learned clause database reduction (protects glue clauses LBD <= 2)
 *   - Luby restarts
 *   - Independent verification of every SAT model against all original clauses
 *
 * Exit codes: 10 = SAT, 20 = UNSAT, 0 = UNKNOWN (conflict limit), 2/3 = error.
 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#include <math.h>

typedef int32_t Lit; /* lit = 2*var + sign (0=pos, 1=neg) */
static inline Lit mkLit(int v, int neg) { return (v << 1) | neg; }
static inline int litVar(Lit l) { return l >> 1; }
static inline int litSign(Lit l) { return l & 1; }
static inline Lit litNeg(Lit l) { return l ^ 1; }

typedef struct {
    int size;
    int learnt;
    int lbd;
    int dead;
    double activity;
    Lit lits[];
} Clause;

typedef struct {
    int *data;
    int sz, cap;
} Vec;

static void vec_init(Vec *v) { v->data = NULL; v->sz = 0; v->cap = 0; }
static void vec_push(Vec *v, int x) {
    if (v->sz == v->cap) {
        v->cap = v->cap ? v->cap * 2 : 8;
        v->data = (int *)realloc(v->data, (size_t)v->cap * sizeof(int));
    }
    v->data[v->sz++] = x;
}

typedef struct {
    int cref;
    Lit blocker;
} Watcher;

typedef struct {
    Watcher *data;
    int sz, cap;
} WVec;

static void wvec_push(WVec *v, Watcher w) {
    if (v->sz == v->cap) {
        v->cap = v->cap ? v->cap * 2 : 8;
        v->data = (Watcher *)realloc(v->data, (size_t)v->cap * sizeof(Watcher));
    }
    v->data[v->sz++] = w;
}

typedef struct {
    int nvars;
    int orig_nclauses;
    Clause **clauses;
    int nclauses, cap_clauses;
    Vec learnts;
    WVec *watches;

    int8_t *assigns;
    int8_t *saved_phase;
    int *level;
    int *reason;
    Lit *trail;
    int trail_sz;
    int *trail_lim;
    int qhead;
    int dec_level;

    double *activity;
    double var_inc;
    double cla_inc;
    int *heap;
    int *heap_pos;
    int heap_sz;

    uint8_t *seen;
    int *lbd_mark;
    int lbd_tick;

    int ok;
    uint64_t conflicts;
    uint64_t propagations;
    uint64_t decisions;
    uint64_t max_conflicts;
} Solver;

static inline int litVal(Solver *s, Lit l) {
    int8_t a = s->assigns[litVar(l)];
    if (a == 0) return 0;
    return litSign(l) ? -a : a;
}

static inline int heap_lt(Solver *s, int u, int v) {
    return s->activity[u] > s->activity[v];
}
static void heap_up(Solver *s, int i) {
    int x = s->heap[i];
    while (i > 0) {
        int p = (i - 1) >> 1;
        if (!heap_lt(s, x, s->heap[p])) break;
        s->heap[i] = s->heap[p];
        s->heap_pos[s->heap[i]] = i;
        i = p;
    }
    s->heap[i] = x;
    s->heap_pos[x] = i;
}
static void heap_down(Solver *s, int i) {
    int x = s->heap[i];
    while (1) {
        int l = (i << 1) + 1;
        if (l >= s->heap_sz) break;
        int r = l + 1;
        int best = (r < s->heap_sz && heap_lt(s, s->heap[r], s->heap[l])) ? r : l;
        if (!heap_lt(s, s->heap[best], x)) break;
        s->heap[i] = s->heap[best];
        s->heap_pos[s->heap[i]] = i;
        i = best;
    }
    s->heap[i] = x;
    s->heap_pos[x] = i;
}
static void heap_insert(Solver *s, int v) {
    if (s->heap_pos[v] != -1) return;
    int i = s->heap_sz++;
    s->heap[i] = v;
    s->heap_pos[v] = i;
    heap_up(s, i);
}
static int heap_pop(Solver *s) {
    int x = s->heap[0];
    s->heap_pos[x] = -1;
    s->heap_sz--;
    if (s->heap_sz > 0) {
        s->heap[0] = s->heap[s->heap_sz];
        s->heap_pos[s->heap[0]] = 0;
        heap_down(s, 0);
    }
    return x;
}
static void var_bump(Solver *s, int v) {
    s->activity[v] += s->var_inc;
    if (s->activity[v] > 1e100) {
        for (int i = 0; i < s->nvars; i++) s->activity[i] *= 1e-100;
        s->var_inc *= 1e-100;
    }
    if (s->heap_pos[v] != -1) heap_up(s, s->heap_pos[v]);
}
static void cla_bump(Solver *s, Clause *c) {
    c->activity += s->cla_inc;
    if (c->activity > 1e20) {
        for (int i = 0; i < s->learnts.sz; i++) {
            Clause *lc = s->clauses[s->learnts.data[i]];
            if (lc && !lc->dead) lc->activity *= 1e-20;
        }
        s->cla_inc *= 1e-20;
    }
}

static void solver_init(Solver *s, int nvars, uint64_t max_conflicts) {
    memset(s, 0, sizeof(*s));
    s->nvars = nvars;
    s->ok = 1;
    s->var_inc = 1.0;
    s->cla_inc = 1.0;
    s->max_conflicts = max_conflicts;
    vec_init(&s->learnts);
    s->watches = (WVec *)calloc((size_t)(2 * nvars), sizeof(WVec));
    s->assigns = (int8_t *)calloc((size_t)nvars, 1);
    s->saved_phase = (int8_t *)calloc((size_t)nvars, 1);
    s->level = (int *)calloc((size_t)nvars, sizeof(int));
    s->reason = (int *)malloc((size_t)nvars * sizeof(int));
    s->trail = (Lit *)malloc((size_t)(nvars + 1) * sizeof(Lit));
    s->trail_lim = (int *)malloc((size_t)(nvars + 2) * sizeof(int));
    s->activity = (double *)calloc((size_t)nvars, sizeof(double));
    s->heap = (int *)malloc((size_t)nvars * sizeof(int));
    s->heap_pos = (int *)malloc((size_t)nvars * sizeof(int));
    s->seen = (uint8_t *)calloc((size_t)nvars, 1);
    s->lbd_mark = (int *)calloc((size_t)(nvars + 2), sizeof(int));
    for (int i = 0; i < nvars; i++) {
        s->reason[i] = -1;
        s->heap_pos[i] = -1;
        s->saved_phase[i] = -1;
        heap_insert(s, i);
    }
}

static void enqueue(Solver *s, Lit l, int reason) {
    int v = litVar(l);
    s->assigns[v] = litSign(l) ? -1 : 1;
    s->saved_phase[v] = s->assigns[v];
    s->level[v] = s->dec_level;
    s->reason[v] = reason;
    s->trail[s->trail_sz++] = l;
}

static int add_clause_raw(Solver *s, Lit *lits, int sz, int learnt, int lbd) {
    if (sz == 0) { s->ok = 0; return -1; }
    if (sz == 1) {
        int val = litVal(s, lits[0]);
        if (val < 0) { s->ok = 0; return -1; }
        if (val == 0) enqueue(s, lits[0], -1);
        return -1;
    }
    Clause *c = (Clause *)malloc(sizeof(Clause) + (size_t)sz * sizeof(Lit));
    c->size = sz;
    c->learnt = learnt;
    c->lbd = lbd;
    c->dead = 0;
    c->activity = learnt ? s->cla_inc : 0.0;
    memcpy(c->lits, lits, (size_t)sz * sizeof(Lit));
    if (s->nclauses == s->cap_clauses) {
        s->cap_clauses = s->cap_clauses ? s->cap_clauses * 2 : 2048;
        s->clauses = (Clause **)realloc(s->clauses, (size_t)s->cap_clauses * sizeof(Clause *));
    }
    int cref = s->nclauses++;
    s->clauses[cref] = c;
    if (learnt) vec_push(&s->learnts, cref);
    Watcher w0 = { cref, lits[1] };
    Watcher w1 = { cref, lits[0] };
    wvec_push(&s->watches[litNeg(lits[0])], w0);
    wvec_push(&s->watches[litNeg(lits[1])], w1);
    return cref;
}

static int compute_lbd(Solver *s, Lit *lits, int sz) {
    s->lbd_tick++;
    int lbd = 0;
    for (int i = 0; i < sz; i++) {
        int lv = s->level[litVar(lits[i])];
        if (s->lbd_mark[lv] != s->lbd_tick) {
            s->lbd_mark[lv] = s->lbd_tick;
            lbd++;
        }
    }
    return lbd;
}

static int propagate(Solver *s) {
    int confl = -1;
    while (s->qhead < s->trail_sz) {
        Lit p = s->trail[s->qhead++];
        s->propagations++;
        WVec *ws = &s->watches[p];
        int i = 0, j = 0;
        while (i < ws->sz) {
            Watcher w = ws->data[i];
            Clause *c = s->clauses[w.cref];
            if (!c || c->dead) { i++; continue; }
            if (litVal(s, w.blocker) > 0) {
                ws->data[j++] = w;
                i++;
                continue;
            }
            Lit false_lit = litNeg(p);
            if (c->lits[0] == false_lit) {
                c->lits[0] = c->lits[1];
                c->lits[1] = false_lit;
            }
            i++;
            Lit first = c->lits[0];
            Watcher wnew = { w.cref, first };
            if (first != w.blocker && litVal(s, first) > 0) {
                ws->data[j++] = wnew;
                continue;
            }
            int found = 0;
            for (int k = 2; k < c->size; k++) {
                if (litVal(s, c->lits[k]) >= 0) {
                    c->lits[1] = c->lits[k];
                    c->lits[k] = false_lit;
                    wvec_push(&s->watches[litNeg(c->lits[1])], wnew);
                    found = 1;
                    break;
                }
            }
            if (found) continue;
            ws->data[j++] = wnew;
            if (litVal(s, first) < 0) {
                confl = w.cref;
                s->qhead = s->trail_sz;
                while (i < ws->sz) ws->data[j++] = ws->data[i++];
            } else {
                enqueue(s, first, w.cref);
            }
        }
        ws->sz = j;
    }
    return confl;
}

static void cancel_until(Solver *s, int lvl) {
    if (s->dec_level <= lvl) return;
    int lim = s->trail_lim[lvl];
    for (int i = s->trail_sz - 1; i >= lim; i--) {
        int v = litVar(s->trail[i]);
        s->assigns[v] = 0;
        s->reason[v] = -1;
        heap_insert(s, v);
    }
    s->trail_sz = lim;
    s->qhead = lim;
    s->dec_level = lvl;
}

static int lit_redundant(Solver *s, Lit p, uint64_t abstract_levels, Vec *seen_vars, Vec *stack) {
    stack->sz = 0;
    vec_push(stack, p);
    int top = seen_vars->sz;
    while (stack->sz > 0) {
        Lit cur = stack->data[--stack->sz];
        int r = s->reason[litVar(cur)];
        Clause *c = s->clauses[r];
        for (int i = 1; i < c->size; i++) {
            Lit q = c->lits[i];
            int v = litVar(q);
            if (!s->seen[v] && s->level[v] > 0) {
                if (s->reason[v] != -1 && ((1ULL << (s->level[v] & 63)) & abstract_levels)) {
                    s->seen[v] = 1;
                    vec_push(seen_vars, v);
                    vec_push(stack, q);
                } else {
                    for (int k = top; k < seen_vars->sz; k++) s->seen[seen_vars->data[k]] = 0;
                    seen_vars->sz = top;
                    return 0;
                }
            }
        }
    }
    return 1;
}

static void analyze(Solver *s, int confl, Vec *out_learnt, int *out_btlevel, int *out_lbd) {
    out_learnt->sz = 0;
    vec_push(out_learnt, 0);
    int pathC = 0;
    Lit p = -1;
    int idx = s->trail_sz - 1;
    int cref = confl;
    Vec seen_vars, stack;
    vec_init(&seen_vars);
    vec_init(&stack);

    do {
        Clause *c = s->clauses[cref];
        if (c->learnt) {
            cla_bump(s, c);
            int nlbd = compute_lbd(s, c->lits, c->size);
            if (nlbd < c->lbd) c->lbd = nlbd;
        }
        int start = (p == -1) ? 0 : 1;
        for (int j = start; j < c->size; j++) {
            Lit q = c->lits[j];
            int v = litVar(q);
            if (!s->seen[v] && s->level[v] > 0) {
                var_bump(s, v);
                s->seen[v] = 1;
                vec_push(&seen_vars, v);
                if (s->level[v] >= s->dec_level) pathC++;
                else vec_push(out_learnt, q);
            }
        }
        while (!s->seen[litVar(s->trail[idx])]) idx--;
        p = s->trail[idx--];
        cref = s->reason[litVar(p)];
        s->seen[litVar(p)] = 0;
        pathC--;
    } while (pathC > 0);
    out_learnt->data[0] = litNeg(p);

    uint64_t abstract_levels = 0;
    for (int i = 1; i < out_learnt->sz; i++)
        abstract_levels |= 1ULL << (s->level[litVar(out_learnt->data[i])] & 63);

    int j = 1;
    for (int i = 1; i < out_learnt->sz; i++) {
        int v = litVar(out_learnt->data[i]);
        if (s->reason[v] == -1 || !lit_redundant(s, out_learnt->data[i], abstract_levels, &seen_vars, &stack)) {
            out_learnt->data[j++] = out_learnt->data[i];
        }
    }
    out_learnt->sz = j;

    for (int i = 0; i < seen_vars.sz; i++) s->seen[seen_vars.data[i]] = 0;
    free(seen_vars.data);
    free(stack.data);

    if (out_learnt->sz == 1) {
        *out_btlevel = 0;
        *out_lbd = 1;
    } else {
        int max_i = 1;
        for (int i = 2; i < out_learnt->sz; i++) {
            if (s->level[litVar(out_learnt->data[i])] > s->level[litVar(out_learnt->data[max_i])])
                max_i = i;
        }
        Lit tmp = out_learnt->data[1];
        out_learnt->data[1] = out_learnt->data[max_i];
        out_learnt->data[max_i] = tmp;
        *out_btlevel = s->level[litVar(out_learnt->data[1])];
        *out_lbd = compute_lbd(s, out_learnt->data, out_learnt->sz);
    }
}

static Solver *g_sort_solver = NULL;
static int cmp_learnt(const void *a, const void *b) {
    int ca = *(const int *)a;
    int cb = *(const int *)b;
    Clause *A = g_sort_solver->clauses[ca];
    Clause *B = g_sort_solver->clauses[cb];
    if (A->lbd != B->lbd) return (B->lbd > A->lbd) - (B->lbd < A->lbd); /* larger LBD first (delete first) */
    if (A->activity != B->activity) return (A->activity > B->activity) - (A->activity < B->activity);
    return 0;
}

static void reduce_db(Solver *s) {
    if (s->learnts.sz < 2000) return;
    g_sort_solver = s;
    qsort(s->learnts.data, (size_t)s->learnts.sz, sizeof(int), cmp_learnt);
    int limit = s->learnts.sz / 2;
    int kept = 0;
    for (int i = 0; i < s->learnts.sz; i++) {
        int cref = s->learnts.data[i];
        Clause *c = s->clauses[cref];
        if (!c || c->dead) continue;
        int locked = (litVal(s, c->lits[0]) > 0 && s->reason[litVar(c->lits[0])] == cref);
        if (i < limit && c->lbd > 2 && c->size > 2 && !locked) {
            c->dead = 1;
            free(c);
            s->clauses[cref] = NULL;
        } else {
            s->learnts.data[kept++] = cref;
        }
    }
    s->learnts.sz = kept;
    /* Clean dead watchers */
    for (int l = 0; l < 2 * s->nvars; l++) {
        WVec *ws = &s->watches[l];
        int j = 0;
        for (int i = 0; i < ws->sz; i++) {
            Clause *c = s->clauses[ws->data[i].cref];
            if (c && !c->dead) ws->data[j++] = ws->data[i];
        }
        ws->sz = j;
    }
}

static uint64_t luby(int i) {
    int size = 1, seq = 0;
    while (size < i + 1) { seq++; size = 2 * size + 1; }
    while (size - 1 != i) {
        size = (size - 1) >> 1;
        seq--;
        i = i % size;
    }
    return 1ULL << seq;
}

static int solve(Solver *s) {
    if (!s->ok) return 20;
    if (propagate(s) != -1) return 20;

    Vec learnt;
    vec_init(&learnt);
    int restart_idx = 0;
    uint64_t next_restart = 64 * luby(restart_idx);
    uint64_t confl_since_restart = 0;
    uint64_t next_reduce = 4000;
    uint64_t reduce_inc = 2000;

    while (1) {
        int confl = propagate(s);
        if (confl != -1) {
            s->conflicts++;
            confl_since_restart++;
            if (s->dec_level == 0) { free(learnt.data); return 20; }
            if (s->max_conflicts && s->conflicts >= s->max_conflicts) {
                free(learnt.data);
                return 0;
            }
            int btlevel = 0, lbd = 0;
            analyze(s, confl, &learnt, &btlevel, &lbd);
            cancel_until(s, btlevel);
            if (learnt.sz == 1) {
                enqueue(s, learnt.data[0], -1);
            } else {
                int cref = add_clause_raw(s, learnt.data, learnt.sz, 1, lbd);
                enqueue(s, learnt.data[0], cref);
            }
            s->var_inc /= 0.95;
            s->cla_inc /= 0.999;
            if (s->conflicts >= next_reduce) {
                reduce_db(s);
                reduce_inc += 500;
                next_reduce = s->conflicts + reduce_inc;
            }
            if (confl_since_restart >= next_restart) {
                cancel_until(s, 0);
                restart_idx++;
                next_restart = 64 * luby(restart_idx);
                confl_since_restart = 0;
            }
        } else {
            int next_v = -1;
            while (s->heap_sz > 0) {
                int v = heap_pop(s);
                if (s->assigns[v] == 0) { next_v = v; break; }
            }
            if (next_v == -1) { free(learnt.data); return 10; }
            s->decisions++;
            s->trail_lim[s->dec_level++] = s->trail_sz;
            Lit dec = mkLit(next_v, s->saved_phase[next_v] < 0 ? 1 : 0);
            enqueue(s, dec, -1);
        }
    }
}

int main(int argc, char **argv) {
    uint64_t max_conflicts = 0;
    if (argc >= 2) max_conflicts = strtoull(argv[1], NULL, 10);

    int nvars = 0, nclauses_hdr = 0;
    char line[4096];
    int got_hdr = 0;
    while (fgets(line, sizeof(line), stdin)) {
        if (line[0] == 'c' || line[0] == '\n' || line[0] == '\r') continue;
        if (line[0] == 'p') {
            if (sscanf(line, "p cnf %d %d", &nvars, &nclauses_hdr) == 2) {
                got_hdr = 1;
                break;
            }
        }
    }
    if (!got_hdr || nvars < 0) {
        fprintf(stderr, "Bad DIMACS header\n");
        return 2;
    }
    Solver s;
    solver_init(&s, nvars, max_conflicts);

    Lit **orig_cls = (Lit **)malloc((size_t)(nclauses_hdr + 16) * sizeof(Lit *));
    int *orig_sz = (int *)malloc((size_t)(nclauses_hdr + 16) * sizeof(int));
    int orig_cap = nclauses_hdr + 16;
    int orig_cnt = 0;

    Vec cur;
    vec_init(&cur);
    int x;
    while (scanf("%d", &x) == 1) {
        if (x == 0) {
            if (orig_cnt == orig_cap) {
                orig_cap *= 2;
                orig_cls = (Lit **)realloc(orig_cls, (size_t)orig_cap * sizeof(Lit *));
                orig_sz = (int *)realloc(orig_sz, (size_t)orig_cap * sizeof(int));
            }
            orig_sz[orig_cnt] = cur.sz;
            orig_cls[orig_cnt] = (Lit *)malloc((size_t)(cur.sz ? cur.sz : 1) * sizeof(Lit));
            if (cur.sz) memcpy(orig_cls[orig_cnt], cur.data, (size_t)cur.sz * sizeof(Lit));
            orig_cnt++;

            int taut = 0;
            int out_sz = 0;
            for (int i = 0; i < cur.sz; i++) {
                Lit l = cur.data[i];
                int dup = 0;
                for (int j = 0; j < out_sz; j++) {
                    if (cur.data[j] == l) { dup = 1; break; }
                    if (cur.data[j] == litNeg(l)) { taut = 1; break; }
                }
                if (taut) break;
                if (!dup) cur.data[out_sz++] = l;
            }
            if (!taut) {
                add_clause_raw(&s, cur.data, out_sz, 0, 0);
            }
            cur.sz = 0;
        } else {
            int v = (x > 0 ? x : -x) - 1;
            int neg = (x < 0) ? 1 : 0;
            vec_push(&cur, mkLit(v, neg));
        }
    }
    free(cur.data);
    s.orig_nclauses = orig_cnt;

    int res = solve(&s);
    if (res == 10) {
        for (int i = 0; i < orig_cnt; i++) {
            int sat = 0;
            for (int j = 0; j < orig_sz[i]; j++) {
                if (litVal(&s, orig_cls[i][j]) > 0) { sat = 1; break; }
            }
            if (!sat) {
                fprintf(stderr, "INTERNAL ERROR: model violates clause %d\n", i);
                return 3;
            }
        }
        printf("s SATISFIABLE\n");
        printf("c conflicts=%llu decisions=%llu propagations=%llu\n",
               (unsigned long long)s.conflicts, (unsigned long long)s.decisions,
               (unsigned long long)s.propagations);
        printf("v");
        for (int i = 0; i < nvars; i++) {
            printf(" %d", s.assigns[i] > 0 ? (i + 1) : -(i + 1));
        }
        printf(" 0\n");
    } else if (res == 20) {
        printf("s UNSATISFIABLE\n");
        printf("c conflicts=%llu decisions=%llu propagations=%llu\n",
               (unsigned long long)s.conflicts, (unsigned long long)s.decisions,
               (unsigned long long)s.propagations);
    } else {
        printf("s UNKNOWN\n");
        printf("c conflicts=%llu decisions=%llu propagations=%llu\n",
               (unsigned long long)s.conflicts, (unsigned long long)s.decisions,
               (unsigned long long)s.propagations);
    }
    return res;
}
