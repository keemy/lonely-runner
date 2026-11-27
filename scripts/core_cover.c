/* Core-cover / covering-number / few-exception / CRT-lift probe for large k.
 *
 *   cc -O3 -o /tmp/core_cover scripts/core_cover.c
 *   /tmp/core_cover tau
 *   /tmp/core_cover lift n p steps          # e.g. 9 19 2,5
 *   /tmp/core_cover lift n p steps ext      # I_ext (few-exception prune)
 *   /tmp/core_cover sample                  # lift a grid of (n,p) at recommended ell
 *
 * Folded covering as in Multiplicity.lean: times {1..h}, h=(p-1)/2,
 * class v covers t iff (n+1)*dist(t*v, p) < p.  τ_n(p) = min cover size.
 * At ell=1, I(n,1,p) is empty iff τ > n (gcdExcept cannot fire for odd p).
 */
#include <stdio.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
#include <stdbool.h>
#include <time.h>

#define MAXN 20
#define MAXH 1024
#define HWORDS 16
#define MAXQ 16384
#define QWORDS 256
#define MAXSTEPS 8
#define MAXB 512

static int n, p, h;
static uint64_t ALL[HWORDS];
static uint64_t cm[MAXH][HWORDS]; /* class i covers time-bits */
static int tlist[MAXH][MAXH];
static int tdeg[MAXH];
static int cls[MAXH]; /* residue of class i (= i+1) */
static long long tau_nodes;
static long long tau_limit = 20000000LL;

static int gcd_int(int a, int b) {
  if (a < 0) a = -a;
  if (b < 0) b = -b;
  while (b) { int t = b; b = a % b; a = t; }
  return a;
}

static bool is_prime(int x) {
  if (x < 2) return false;
  if (x % 2 == 0) return x == 2;
  for (int d = 3; d * d <= x; d += 2)
    if (x % d == 0) return false;
  return true;
}

static int dist_mod(int a, int mod) {
  int r = a % mod;
  if (r < 0) r += mod;
  return r < mod - r ? r : mod - r;
}

static void bit_or(uint64_t *a, const uint64_t *b, int nw) {
  for (int i = 0; i < nw; i++) a[i] |= b[i];
}

static bool bit_subset(const uint64_t *a, const uint64_t *b, int nw) {
  for (int i = 0; i < nw; i++)
    if (a[i] != (a[i] & b[i])) return false;
  return true;
}

static int hwords(void) { return (h + 63) >> 6; }

static void tau_init(void) {
  h = (p - 1) / 2;
  int nw = hwords();
  memset(ALL, 0, sizeof(ALL));
  memset(cm, 0, sizeof(cm));
  memset(tdeg, 0, sizeof(tdeg));
  for (int t = 0; t < h; t++) ALL[t >> 6] |= 1ULL << (t & 63);
  for (int i = 0; i < h; i++) {
    int v = i + 1;
    cls[i] = v;
    for (int t = 0; t < h; t++) {
      int tt = t + 1;
      if ((n + 1) * dist_mod(tt * v, p) < p) {
        cm[i][t >> 6] |= 1ULL << (t & 63);
        tlist[t][tdeg[t]++] = i;
      }
    }
  }
  (void)nw;
}

static int greedy_cover(void) {
  uint64_t cov[HWORDS];
  memset(cov, 0, sizeof(cov));
  int used[MAXH];
  memset(used, 0, sizeof(used));
  int s = 0;
  int nw = hwords();
  for (;;) {
    if (bit_subset(ALL, cov, nw)) return s;
    int best = -1, bestpc = -1;
    for (int i = 0; i < h; i++) {
      if (used[i]) continue;
      int pc = 0;
      for (int w = 0; w < nw; w++)
        pc += __builtin_popcountll(cm[i][w] & ~cov[w]);
      if (pc > bestpc) { bestpc = pc; best = i; }
    }
    if (best < 0 || bestpc <= 0) return 999;
    used[best] = 1;
    bit_or(cov, cm[best], nw);
    s++;
    if (s > n + 2) return s;
  }
}

static bool cover_dfs(uint64_t *cov, uint8_t *used, int depth, int s) {
  if (++tau_nodes > tau_limit) return false;
  int nw = hwords();
  if (bit_subset(ALL, cov, nw)) return true;
  if (depth >= s) return false;
  int best_t = -1, best_d = 1 << 30;
  for (int t = 0; t < h; t++) {
    if (cov[t >> 6] & (1ULL << (t & 63))) continue;
    int d = 0;
    for (int k = 0; k < tdeg[t]; k++)
      if (!used[tlist[t][k]]) d++;
    if (d == 0) return false;
    if (d < best_d) { best_d = d; best_t = t; }
  }
  if (best_t < 0) return true;
  int buf[MAXH], nb = 0;
  for (int k = 0; k < tdeg[best_t]; k++) {
    int v = tlist[best_t][k];
    if (!used[v]) buf[nb++] = v;
  }
  for (int i = 0; i < nb; i++) {
    int v = buf[i];
    used[v] = 1;
    uint64_t nxt[HWORDS];
    memcpy(nxt, cov, nw * sizeof(uint64_t));
    bit_or(nxt, cm[v], nw);
    if (cover_dfs(nxt, used, depth + 1, s)) return true;
    used[v] = 0;
  }
  return false;
}

static int exists_cover(int s, int *capped) {
  if (s <= 0) return 0;
  uint8_t used[MAXH];
  memset(used, 0, (size_t)h);
  tau_nodes = 0;
  uint64_t cov[HWORDS];
  memset(cov, 0, sizeof(cov));
  if (cover_dfs(cov, used, 0, s)) return 1;
  if (tau_nodes > tau_limit) *capped = 1;
  return 0;
}

/* Classify into empty1 / strict / branch2 / core. Exact τ only when cheap. */
static int tau_bucket(int *capped, const char **bucket) {
  *capped = 0;
  int m = (p - 1) / (n + 1);
  if (m <= 0) {
    *bucket = "empty1";
    return n + 1;
  }
  int gr = greedy_cover();
  /* greedy is an upper bound on τ. */
  if (gr <= n - 2) {
    *bucket = "core";
    return gr;
  }
  if (gr == n - 1) {
    if (exists_cover(n - 2, capped)) {
      *bucket = "core";
      return n - 2;
    }
    *bucket = *capped ? "capped" : "branch2";
    return n - 1;
  }
  if (gr == n) {
    if (exists_cover(n - 1, capped)) {
      if (exists_cover(n - 2, capped)) {
        *bucket = "core";
        return n - 2;
      }
      *bucket = *capped ? "capped" : "branch2";
      return n - 1;
    }
    *bucket = *capped ? "capped" : "strict";
    return n;
  }
  /* greedy > n: either empty at ell=1 or greedy is loose */
  if (exists_cover(n, capped)) {
    if (exists_cover(n - 1, capped)) {
      *bucket = "branch2";
      return n - 1;
    }
    *bucket = *capped ? "capped" : "strict";
    return n;
  }
  *bucket = *capped ? "capped" : "empty1";
  return n + 1;
}

/* ---------- few-exception ---------- */

static bool few_exception(const int *u, int ell, int prime) {
  int q = ell * prime;
  for (int d = 2; d <= q; d++) {
    if (q % d != 0) continue;
    if (!is_prime(d)) continue;
    int e = 0;
    for (int i = 0; i < n; i++)
      if (u[i] % d != 0) e++;
    if (e >= 1 && e < n && e * ((2 * d - 1) / (n + 1) + 1) < d)
      return true;
  }
  return false;
}

static int emax_for(int d) {
  /* largest e with e*((2d-1)/(n+1)+1) < d */
  int add = (2 * d - 1) / (n + 1) + 1;
  if (add <= 0) return 0;
  int e = (d - 1) / add;
  if (e >= n) e = n - 1;
  if (e < 1) e = 0;
  while (e >= 1 && !(e * add < d)) e--;
  return e;
}

/* ---------- lift (full-circle covering, gate.c style) ---------- */

typedef struct {
  int Q, nwords, nbits, max_new;
  uint64_t full[QWORDS];
  uint64_t mask[MAXQ][QWORDS];
} Ctx;

static int nsteps, steps[MAXSTEPS];
static Ctx ctxs[MAXSTEPS + 1];
static int ells[MAXSTEPS + 1];
static long long nodes, hits;
static long long node_limit = 200000000LL;
static int use_ext;
static int timed_out;

static void ctx_init(Ctx *C, int N, int ell, int prime) {
  memset(C, 0, sizeof(*C));
  C->Q = ell * prime;
  if (C->Q > MAXQ) {
    fprintf(stderr, "Q=%d exceeds MAXQ=%d\n", C->Q, MAXQ);
    exit(3);
  }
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
  for (int i = 0; i < C->nwords; i++)
    if (w[i] != C->full[i]) return false;
  return true;
}

static int pop_words(const Ctx *C, const uint64_t *w) {
  int s = 0;
  for (int i = 0; i < C->nwords; i++) s += __builtin_popcountll(w[i]);
  return s;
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

static bool lift_coords2(int step, const int *seed, int depth,
                         uint64_t *covered, int *u);

static bool lift_coords2(int step, const int *seed, int depth,
                         uint64_t *covered, int *u) {
  int c = steps[step];
  Ctx *C = &ctxs[step + 1];
  int ell = ells[step];
  int qold = ell * p;
  if (++nodes > node_limit) { timed_out = 1; return false; }
  if (depth == n) {
    if (!is_full(C, covered)) return false;
    if (!gcd_coprime_n(u, n, C->Q)) return false;
    if (use_ext && few_exception(u, ells[step + 1], p)) return false;
    if (step + 1 == nsteps) {
      hits++;
      fprintf(stderr, "  witness ell=%d fewexc=%d:", ells[step + 1],
              few_exception(u, ells[step + 1], p));
      for (int i = 0; i < n; i++) fprintf(stderr, " %d", u[i]);
      fprintf(stderr, "\n");
      return true;
    }
    uint64_t z[QWORDS];
    memset(z, 0, C[1].nwords * sizeof(uint64_t));
    int u2[MAXN];
    return lift_coords2(step + 1, u, 0, z, u2);
  }
  int left = n - depth;
  int unc = C->nbits - pop_words(C, covered);
  if (unc > left * C->max_new) return false;
  /* a0=0 on a power-of-2 prefix helps; keep all digits, first coord
     still tries a=0 first. */
  for (int a = 0; a < c; a++) {
    int ui = seed[depth] + a * qold;
    if (ui >= C->Q || ui % p == 0) continue;
    uint64_t nxt[QWORDS];
    memcpy(nxt, covered, C->nwords * sizeof(uint64_t));
    for (int i = 0; i < C->nwords; i++) nxt[i] |= C->mask[ui][i];
    u[depth] = ui;
    if (lift_coords2(step, seed, depth + 1, nxt, u)) return true;
    if (timed_out) return false;
  }
  return false;
}

/* Level-1 MRV cover search (with replacement) on residues 1..p-1,
   then lift.  Combinations-with-replacement via nondecreasing indices. */
static int B1[MAXB], nB1;
static uint64_t m1[MAXB][QWORDS];
static int max_new1;

static bool combo_dfs(int start, int depth, uint64_t *covered, int *acc) {
  Ctx *C = &ctxs[0];
  if (++nodes > node_limit) { timed_out = 1; return false; }
  if (depth == n) {
    if (!is_full(C, covered)) return false;
    if (!gcd_coprime_n(acc, n, C->Q)) return false;
    if (use_ext && few_exception(acc, 1, p)) return false;
    if (nsteps == 0) { hits++; return true; }
    uint64_t z[QWORDS];
    memset(z, 0, sizeof(z));
    int u2[MAXN];
    return lift_coords2(0, acc, 0, z, u2);
  }
  int left = n - depth;
  int unc = C->nbits - pop_words(C, covered);
  if (unc > left * max_new1) return false;
  for (int i = start; i < nB1; i++) {
    uint64_t nxt[QWORDS];
    memcpy(nxt, covered, C->nwords * sizeof(uint64_t));
    for (int w = 0; w < C->nwords; w++) nxt[w] |= m1[i][w];
    acc[depth] = B1[i];
    if (combo_dfs(i, depth + 1, nxt, acc)) return true;
    if (timed_out) return false;
  }
  return false;
}

/* MRV level-1: pick an uncovered time of min degree, try covering residues
   (repeats allowed). Once the circle is covered, remaining coords are slack
   and range over B. */
static int tcover[MAXQ][MAXB];
static int tcover_deg[MAXQ];

static bool mrv_dfs(uint64_t *covered, int depth, int *acc) {
  Ctx *C = &ctxs[0];
  if (++nodes > node_limit) { timed_out = 1; return false; }
  int full = is_full(C, covered);
  if (full && depth == n) {
    if (!gcd_coprime_n(acc, n, C->Q)) return false;
    if (use_ext && few_exception(acc, 1, p)) return false;
    if (nsteps == 0) { hits++; return true; }
    uint64_t z[QWORDS];
    memset(z, 0, sizeof(z));
    int u2[MAXN];
    return lift_coords2(0, acc, 0, z, u2);
  }
  if (depth >= n) return false;
  if (full) {
    /* slack coordinates: any residue in B, nondecreasing to cut perms */
    int start = 0;
    if (depth > 0) {
      int last = acc[depth - 1];
      while (start < nB1 && B1[start] < last) start++;
    }
    for (int i = start; i < nB1; i++) {
      acc[depth] = B1[i];
      if (mrv_dfs(covered, depth + 1, acc)) return true;
      if (timed_out) return false;
    }
    return false;
  }
  int left = n - depth;
  int unc = C->nbits - pop_words(C, covered);
  if (unc > left * max_new1) return false;
  int best_t = -1, best_d = 1 << 30;
  for (int t = 0; t < C->Q; t++) {
    if (covered[t >> 6] & (1ULL << (t & 63))) continue;
    int d = tcover_deg[t];
    if (d < best_d) { best_d = d; best_t = t; }
  }
  if (best_t < 0 || best_d == 0) return false;
  for (int k = 0; k < tcover_deg[best_t]; k++) {
    int idx = tcover[best_t][k];
    acc[depth] = B1[idx];
    uint64_t nxt[QWORDS];
    memcpy(nxt, covered, C->nwords * sizeof(uint64_t));
    for (int w = 0; w < C->nwords; w++) nxt[w] |= m1[idx][w];
    if (mrv_dfs(nxt, depth + 1, acc)) return true;
    if (timed_out) return false;
  }
  return false;
}

static bool run_lift(int use_mrv) {
  ells[0] = 1;
  ctx_init(&ctxs[0], n, 1, p);
  int ell = 1;
  for (int i = 0; i < nsteps; i++) {
    ell *= steps[i];
    ells[i + 1] = ell;
    ctx_init(&ctxs[i + 1], n, ell, p);
  }
  nB1 = 0;
  max_new1 = ctxs[0].max_new;
  memset(tcover_deg, 0, sizeof(tcover_deg));
  for (int x = 1; x < p; x++) {
    if (nB1 >= MAXB) break;
    B1[nB1] = x;
    memcpy(m1[nB1], ctxs[0].mask[x], ctxs[0].nwords * sizeof(uint64_t));
    for (int t = 0; t < p; t++) {
      if (ctxs[0].mask[x][t >> 6] & (1ULL << (t & 63))) {
        if (tcover_deg[t] < MAXB)
          tcover[t][tcover_deg[t]++] = nB1;
      }
    }
    nB1++;
  }
  nodes = hits = 0;
  timed_out = 0;
  uint64_t covered[QWORDS];
  memset(covered, 0, sizeof(covered));
  int acc[MAXN];
  bool found;
  if (use_mrv)
    found = mrv_dfs(covered, 0, acc);
  else
    found = combo_dfs(0, 0, covered, acc);
  return found;
}

static void parse_steps(const char *s) {
  nsteps = 0;
  while (*s) {
    steps[nsteps++] = strtol((char *)s, (char **)&s, 10);
    if (*s == ',') s++;
  }
}

/* recommended factorization of target ell */
static void rec_steps(int k, int *out, int *nout, int overshoot) {
  int ell = k;
  if (overshoot && is_prime(k)) ell = k * 8;
  *nout = 0;
  int x = ell;
  while (x % 2 == 0) { out[(*nout)++] = 2; x /= 2; }
  for (int d = 3; d * d <= x; d += 2)
    while (x % d == 0) { out[(*nout)++] = d; x /= d; }
  if (x > 1) out[(*nout)++] = x;
}

static int primes_buf[512], nprimes;

static void sieve_primes(int lim) {
  static uint8_t mark[8192];
  memset(mark, 0, sizeof(mark));
  nprimes = 0;
  for (int i = 2; i <= lim; i++) {
    if (mark[i]) continue;
    primes_buf[nprimes++] = i;
    if ((long)i * i <= lim)
      for (int j = i * i; j <= lim; j += i) mark[j] = 1;
  }
}

static void cmd_tau(int nlo, int nhi, int plim) {
  printf("# n p k h m lb greedy tau capped emax2 emax3 emax_p bucket\n");
  for (n = nlo; n <= nhi; n++) {
    for (int pi = 0; pi < nprimes; pi++) {
      p = primes_buf[pi];
      if (p > plim) break;
      if (p <= 2) continue;
      tau_init();
      int m = (p - 1) / (n + 1);
      int lb = m <= 0 ? n + 1 : (h + m - 1) / m;
      int gr = greedy_cover();
      int capped = 0;
      const char *bucket = "core";
      int tau = tau_bucket(&capped, &bucket);
      int e2 = emax_for(2), e3 = emax_for(3), ep = emax_for(p);
      printf("n=%d p=%d k=%d h=%d m=%d lb=%d greedy=%d tau=%d capped=%d "
             "emax2=%d emax3=%d emax_p=%d bucket=%s\n",
             n, p, n + 1, h, m, lb, gr, tau, capped, e2, e3, ep, bucket);
      fflush(stdout);
    }
  }
}

static void cmd_lift(int argc, char **argv) {
  n = atoi(argv[2]);
  p = atoi(argv[3]);
  parse_steps(argv[4]);
  use_ext = (argc >= 6 && strcmp(argv[5], "ext") == 0);
  clock_t t0 = clock();
  int use_mrv = n >= 9;
  bool found = run_lift(use_mrv);
  double dt = (double)(clock() - t0) / CLOCKS_PER_SEC;
  int ell = 1;
  for (int i = 0; i < nsteps; i++) ell *= steps[i];
  printf("n=%d p=%d ell=%d ext=%d found_improper=%d timeout=%d hits=%lld "
         "nodes=%lld time=%.3fs steps=%s\n",
         n, p, ell, use_ext, found && !timed_out, timed_out, hits, nodes, dt,
         argv[4]);
}

static void cmd_sample(void) {
  /* For each n=8..16, try a handful of small primes at recommended lifts. */
  int ns[] = {8, 9, 10, 11, 12, 13, 14, 15, 16};
  printf("# lift sample (vanilla I, then I_ext). found=1 means leftover improper.\n");
  for (int ni = 0; ni < 9; ni++) {
    n = ns[ni];
    int k = n + 1;
    int st[MAXSTEPS], ns_st;
    rec_steps(k, st, &ns_st, is_prime(k));
    char buf[64];
    int off = 0;
    for (int i = 0; i < ns_st; i++)
      off += snprintf(buf + off, sizeof(buf) - off, "%s%d", i ? "," : "", st[i]);
    int tried = 0;
    for (int pi = 0; pi < nprimes && tried < 8; pi++) {
      p = primes_buf[pi];
      if (p <= n + 1) continue;
      if (p > 3 * n + 20 && tried >= 3) continue;
      if (p > 80) break;
      nsteps = ns_st;
      memcpy(steps, st, sizeof(int) * ns_st);
      if ((long)k * p > MAXQ && (long)(is_prime(k) ? k * 8 : k) * p > MAXQ) {
        printf("n=%d p=%d skip Q too big\n", n, p);
        continue;
      }
      tried++;
      for (int ext = 0; ext <= 1; ext++) {
        use_ext = ext;
        clock_t t0 = clock();
        node_limit = 50000000LL;
        bool found = run_lift(n >= 9);
        double dt = (double)(clock() - t0) / CLOCKS_PER_SEC;
        int ell = 1;
        for (int i = 0; i < nsteps; i++) ell *= steps[i];
        const char *res = timed_out ? "timeout" :
                          (found ? "I_nonempty" : "I_empty");
        printf("n=%d p=%d k=%d ell=%d steps=%s ext=%d %s hits=%lld nodes=%lld "
               "time=%.3fs\n",
               n, p, k, ell, buf, ext, res, hits, nodes, dt);
        fflush(stdout);
      }
    }
  }
}

int main(int argc, char **argv) {
  if (argc < 2) {
    fprintf(stderr,
            "usage:\n"
            "  %s tau [nlo nhi plim]\n"
            "  %s lift n p steps [ext]\n"
            "  %s sample\n",
            argv[0], argv[0], argv[0]);
    return 2;
  }
  sieve_primes(400);
  if (strcmp(argv[1], "tau") == 0) {
    int nlo = argc > 2 ? atoi(argv[2]) : 6;
    int nhi = argc > 3 ? atoi(argv[3]) : 18;
    int plim = argc > 4 ? atoi(argv[4]) : 250;
    cmd_tau(nlo, nhi, plim);
    return 0;
  }
  if (strcmp(argv[1], "lift") == 0) {
    if (argc < 5) return 2;
    cmd_lift(argc, argv);
    return 0;
  }
  if (strcmp(argv[1], "sample") == 0) {
    cmd_sample();
    return 0;
  }
  fprintf(stderr, "unknown cmd %s\n", argv[1]);
  return 2;
}
