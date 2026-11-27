/* Prime-gate prototype matching I(n, ell_final, p) via lift chain.
   cc -O3 -o /tmp/gate scripts/gate.c && /tmp/gate 6 41 2,2,2,7 */
#include <stdio.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
#include <stdbool.h>
#include <time.h>

#define MAXN 8
#define MAXWORDS 80
#define MAXQ 8192
#define MAXB 512

static int n, p;
static int nsteps;
static int steps[8];

static int gcd_int(int a, int b) {
  while (b) { int t = b; b = a % b; a = t; }
  return a < 0 ? -a : a;
}

static bool gcd_coprime_n(const int *v, int k, int mod) {
  int pref[MAXN], suf[MAXN];
  pref[0] = v[0];
  for (int i = 1; i < k; i++) pref[i] = gcd_int(pref[i - 1], v[i]);
  suf[k - 1] = v[k - 1];
  for (int i = k - 2; i >= 0; i--) suf[i] = gcd_int(suf[i + 1], v[i]);
  for (int skip = 0; skip < k; skip++) {
    int g;
    if (skip == 0) g = suf[1];
    else if (skip == k - 1) g = pref[k - 2];
    else g = gcd_int(pref[skip - 1], suf[skip + 1]);
    if (gcd_int(g, mod) != 1) return false;
  }
  return true;
}

typedef struct {
  int Q, nwords, nbits, max_new;
  uint64_t full[MAXWORDS];
  uint64_t mask[MAXQ][MAXWORDS];
} Ctx;

static void ctx_init(Ctx *C, int N, int ell, int prime) {
  memset(C, 0, sizeof(*C));
  C->Q = ell * prime;
  C->nbits = C->Q;
  C->nwords = (C->Q + 63) >> 6;
  for (int t = 0; t < C->Q; t++) C->full[t >> 6] |= 1ULL << (t & 63);
  C->max_new = 0;
  for (int x = 0; x < C->Q; x++) {
    if (x % prime == 0) continue;
    uint64_t *w = C->mask[x];
    for (int t = 0; t < C->Q; t++) {
      int r = (int)((1LL * t * x) % C->Q);
      int d = r < C->Q - r ? r : C->Q - r;
      if (!(C->Q <= (N + 1) * d)) w[t >> 6] |= 1ULL << (t & 63);
    }
    int pc = 0;
    for (int i = 0; i < C->nwords; i++) pc += __builtin_popcountll(w[i]);
    if (pc > C->max_new) C->max_new = pc;
  }
}

static bool is_full(const Ctx *C, const uint64_t *w) {
  for (int i = 0; i < C->nwords; i++) if (w[i] != C->full[i]) return false;
  return true;
}

static int pop_words(const Ctx *C, const uint64_t *w) {
  int s = 0;
  for (int i = 0; i < C->nwords; i++) s += __builtin_popcountll(w[i]);
  return s;
}

static long long nodes, hits;

static bool fiber_dfs(const Ctx *C, const int *seed, int ell, int c, int depth,
                      uint64_t *covered, int *u) {
  nodes++;
  if (depth == n) {
    if (!is_full(C, covered)) return false;
    if (!gcd_coprime_n(u, n, C->Q)) return false;
    hits++;
    return true;
  }
  int left = n - depth;
  int unc = C->nbits - pop_words(C, covered);
  if (unc > left * C->max_new) return false;
  int qold = ell * p;
  for (int a = 0; a < c; a++) {
    int ui = seed[depth] + a * qold;
    if (ui >= C->Q || ui % p == 0) continue;
    uint64_t nxt[MAXWORDS];
    memcpy(nxt, covered, C->nwords * sizeof(uint64_t));
    for (int i = 0; i < C->nwords; i++) nxt[i] |= C->mask[ui][i];
    u[depth] = ui;
    if (fiber_dfs(C, seed, ell, c, depth + 1, nxt, u)) return true;
  }
  return false;
}

/* Recursively walk the whole chain from an ell=1 seed. */
static Ctx ctxs[8];
static int ells[8];

static bool chain_from(int step, const int *v) {
  if (step == nsteps) return true; /* survived to empty? wait: we want NO improper at end.
       If step==nsteps, v is improper at final ell — FOUND, return false from search.
       This function returns true if a final improper exists. */
  return false;
}

/* Lift seed at current step through remaining steps. Returns true if a final improper exists. */
static bool lift_rest(int step, const int *v) {
  if (step >= nsteps) return true;
  int c = steps[step];
  Ctx *C = &ctxs[step + 1];
  int ell = ells[step];
  uint64_t covered[MAXWORDS];
  memset(covered, 0, C->nwords * sizeof(uint64_t));
  int u[MAXN];
  /* Collect all improper lifts at this step; recurse. For last step, can stop at first. */
  /* Full enumeration with prune; on last step stop at first hit. */
  /* We need existence of a full chain, so DFS both fiber coords AND remaining steps.
     Do: enumerate improper lifts, then lift_rest(step+1, lift). */
  /* Iterative fiber DFS that records? Use recursive coord DFS that at leaves calls lift_rest. */
  (void)v; (void)c; (void)ell; (void)u;
  return false;
}

/* Coordinate DFS that at a full improper lift continues the chain. */
static bool lift_coords(int step, const int *seed, int depth, uint64_t *covered, int *u) {
  int c = steps[step];
  Ctx *C = &ctxs[step + 1];
  int ell = ells[step];
  int qold = ell * p;
  if (depth == n) {
    if (!is_full(C, covered)) return false;
    if (!gcd_coprime_n(u, n, C->Q)) return false;
    if (step + 1 == nsteps) { hits++; return true; }
    return lift_coords(step + 1, u, 0, covered /* placeholder */, u /* replaced */);
  }
  int left = n - depth;
  int unc = C->nbits - pop_words(C, covered);
  if (unc > left * C->max_new) return false;
  for (int a = 0; a < c; a++) {
    int ui = seed[depth] + a * qold;
    if (ui >= C->Q || ui % p == 0) continue;
    uint64_t nxt[MAXWORDS];
    memcpy(nxt, covered, C->nwords * sizeof(uint64_t));
    for (int i = 0; i < C->nwords; i++) nxt[i] |= C->mask[ui][i];
    u[depth] = ui;
    if (lift_coords(step, seed, depth + 1, nxt, u)) return true;
  }
  return false;
}

static bool lift_start(int step, const int *seed) {
  Ctx *C = &ctxs[step + 1];
  uint64_t covered[MAXWORDS];
  memset(covered, 0, sizeof(covered));
  int u[MAXN];
  return lift_coords(step, seed, 0, covered, u);
}

/* Fix lift_coords last-step vs mid-step: after building u at this level, recurse with a FRESH
   cover at the next level. */
static bool lift_coords2(int step, const int *seed, int depth, uint64_t *covered, int *u);

static bool lift_coords2(int step, const int *seed, int depth, uint64_t *covered, int *u) {
  int c = steps[step];
  Ctx *C = &ctxs[step + 1];
  int ell = ells[step];
  int qold = ell * p;
  nodes++;
  if (depth == n) {
    if (!is_full(C, covered)) return false;
    if (!gcd_coprime_n(u, n, C->Q)) return false;
    if (step + 1 == nsteps) { hits++; return true; }
    uint64_t z[MAXWORDS];
    memset(z, 0, sizeof(z));
    int u2[MAXN];
    return lift_coords2(step + 1, u, 0, z, u2);
  }
  int left = n - depth;
  int unc = C->nbits - pop_words(C, covered);
  if (unc > left * C->max_new) return false;
  for (int a = 0; a < c; a++) {
    int ui = seed[depth] + a * qold;
    if (ui >= C->Q || ui % p == 0) continue;
    uint64_t nxt[MAXWORDS];
    memcpy(nxt, covered, C->nwords * sizeof(uint64_t));
    for (int i = 0; i < C->nwords; i++) nxt[i] |= C->mask[ui][i];
    u[depth] = ui;
    if (lift_coords2(step, seed, depth + 1, nxt, u)) return true;
  }
  return false;
}

static int B[MAXB], nB;
static uint64_t m1[MAXB][MAXWORDS];
static int max_new1;

static bool combo_dfs(int start, int depth, uint64_t *covered, int *acc) {
  Ctx *C = &ctxs[0];
  if (depth == n) {
    if (!is_full(C, covered)) return false;
    if (!gcd_coprime_n(acc, n, C->Q)) return false;
    /* lift this seed through the chain */
    uint64_t z[MAXWORDS];
    memset(z, 0, sizeof(z));
    int u2[MAXN];
    return lift_coords2(0, acc, 0, z, u2);
  }
  int left = n - depth;
  int unc = C->nbits - pop_words(C, covered);
  if (unc > left * max_new1) return false;
  for (int i = start; i < nB; i++) {
    uint64_t nxt[MAXWORDS];
    memcpy(nxt, covered, C->nwords * sizeof(uint64_t));
    for (int w = 0; w < C->nwords; w++) nxt[w] |= m1[i][w];
    acc[depth] = B[i];
    if (combo_dfs(i, depth + 1, nxt, acc)) return true;
  }
  return false;
}

int main(int argc, char **argv) {
  if (argc < 4) {
    fprintf(stderr, "usage: %s n p steps  (e.g. 6 41 2,2,2,7)\n", argv[0]);
    return 2;
  }
  n = atoi(argv[1]);
  p = atoi(argv[2]);
  nsteps = 0;
  char *s = argv[3];
  while (*s) {
    steps[nsteps++] = strtol(s, &s, 10);
    if (*s == ',') s++;
  }
  clock_t t0 = clock();
  ells[0] = 1;
  ctx_init(&ctxs[0], n, 1, p);
  int ell = 1;
  for (int i = 0; i < nsteps; i++) {
    ell *= steps[i];
    ells[i + 1] = ell;
    ctx_init(&ctxs[i + 1], n, ell, p);
  }
  nB = 0;
  max_new1 = ctxs[0].max_new;
  for (int x = 1; x < p; x++) {
    B[nB] = x;
    memcpy(m1[nB], ctxs[0].mask[x], ctxs[0].nwords * sizeof(uint64_t));
    nB++;
  }
  uint64_t covered[MAXWORDS];
  memset(covered, 0, sizeof(covered));
  int acc[MAXN];
  nodes = hits = 0;
  bool found = combo_dfs(0, 0, covered, acc);
  double dt = (double)(clock() - t0) / CLOCKS_PER_SEC;
  printf("n=%d p=%d steps=%s found_improper=%d hits=%lld nodes=%lld time=%.3fs\n",
         n, p, argv[3], found, hits, nodes, dt);
  return found ? 1 : 0;
}
