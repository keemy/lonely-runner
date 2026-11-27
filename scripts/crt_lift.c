/* CoverChecker-style MRV lift with CRT split and frozen-orbit detection.
 *
 * The old combo_dfs hung on empty I(n,ℓ,p) because it walked (p-1)^n.
 * This matches CoverChecker.coverChainSearch: v0=1, folded half, progressive
 * forbidding, rem=1 firstUncovered, UInt64 fast-witness lift, a0=0 on a
 * 2-power prefix.
 *
 * Extra vs CoverChecker:
 *   - few-exception prune (I_ext)
 *   - CRT: emptiness at f1 or f2 ⇒ emptiness at f1*f2; otherwise pair leftovers
 *     that agree mod p
 *   - frozen coords: digits forced to 0 through a 2-adic prefix (Allikvere §5)
 *
 *   cc -O3 -o /tmp/crt_lift scripts/crt_lift.c
 *   /tmp/crt_lift n p steps [ext]
 *   /tmp/crt_lift crt n p f1 f2 [ext]
 *   /tmp/crt_lift survey
 */
#include <stdio.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
#include <stdbool.h>
#include <time.h>

#define MAXN 16
#define MAXHALF 256
#define MAXSTEPS 8
#define TWORDS 4

static int n, p, half;
static uint64_t FULL[TWORDS];
static uint64_t foldmask[MAXHALF + 1][TWORDS];
static int coverers[MAXHALF][MAXHALF];
static int ndeg[MAXHALF];

static int nsteps;
static int steps[MAXSTEPS];
static int fix0[MAXSTEPS]; /* 1 on a 2-power prefix */
static int use_ext;

static long long nodes, hits, lifts;
static long long node_limit = 500000000LL;
static int timed_out;
static int dump_witness = 1;
static int leftover_modp[64][MAXN];
static int nleftover;
static int max_leftover = 32;
static int frozen_count[MAXN];
static int frozen_trials;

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

static void bits_zero(uint64_t *b) { memset(b, 0, TWORDS * sizeof(uint64_t)); }
static void bits_or(uint64_t *a, const uint64_t *b) {
  for (int i = 0; i < TWORDS; i++) a[i] |= b[i];
}
static bool bits_eq(const uint64_t *a, const uint64_t *b) {
  for (int i = 0; i < TWORDS; i++) if (a[i] != b[i]) return false;
  return true;
}
static bool bit_test(const uint64_t *b, int t) {
  return (b[t >> 6] >> (t & 63)) & 1ULL;
}
static void bit_set(uint64_t *b, int t) { b[t >> 6] |= 1ULL << (t & 63); }

static bool few_exception(const int *u, int ell) {
  int q = ell * p;
  for (int d = 2; d <= q; d++) {
    if (q % d != 0 || !is_prime(d)) continue;
    int e = 0;
    for (int i = 0; i < n; i++) if (u[i] % d != 0) e++;
    if (e >= 1 && e < n && e * ((2 * d - 1) / (n + 1) + 1) < d) return true;
  }
  return false;
}

static bool gcd_coprime_n(const int *v, int mod) {
  int pref[MAXN], suf[MAXN];
  pref[0] = v[0];
  for (int i = 1; i < n; i++) pref[i] = gcd_int(pref[i - 1], v[i]);
  suf[n - 1] = v[n - 1];
  for (int i = n - 2; i >= 0; i--) suf[i] = gcd_int(suf[i + 1], v[i]);
  for (int skip = 0; skip < n; skip++) {
    int g = skip == 0 ? suf[1] : skip == n - 1 ? pref[n - 2]
                                               : gcd_int(pref[skip - 1], suf[skip + 1]);
    if (gcd_int(g, mod) != 1) return false;
  }
  return true;
}

static bool has_witness(int ell, const int *u) {
  int q = ell * p;
  for (int t = 0; t < q; t++) {
    bool ok = true;
    for (int i = 0; i < n; i++) {
      int r = (int)((1LL * t * u[i]) % q);
      int d = r < q - r ? r : q - r;
      if (!(q <= (n + 1) * d)) { ok = false; break; }
    }
    if (ok) return true;
  }
  return false;
}

static uint64_t good64(int ell, int ui, const int *ts, int nts, int q) {
  uint64_t m = 0;
  for (int j = 0; j < nts; j++) {
    int t = ts[j];
    int r = (int)((1LL * t * ui) % q);
    int d = r < q - r ? r : q - r;
    if (q <= (n + 1) * d) m |= 1ULL << j;
  }
  return m;
}

static void build_fast_times(int ell, int c, int *ts, int *nts) {
  int q = c * ell * p;
  *nts = 0;
  int kmax = (c * ell) / 2;
  if (kmax > 40) kmax = 40;
  for (int k = 1; k <= kmax && *nts < 64; k++) {
    int t = k * p;
    if (t < q) ts[(*nts)++] = t;
  }
  for (int t = 1; t < 32 && *nts < 64; t++)
    if (t < q && t % p != 0) ts[(*nts)++] = t;
}

typedef struct {
  int step, ell, c, qold, qnew, cache_c, nts;
  int ts[64];
  int seed[MAXN];
  uint64_t cache[MAXN][20];
} LiftFrame;

static bool lift_from(int step, int ell, const int *seed);

static bool lift_dfs(LiftFrame *F, int depth, uint64_t alive, int *u, int *adig) {
  if (++nodes > node_limit) { timed_out = 1; return false; }
  if (depth == n) {
    if (alive != 0) return false;
    for (int i = 0; i < n; i++)
      if (u[i] % p == 0 || u[i] >= F->qnew) return false;
    if (!gcd_coprime_n(u, F->qnew)) return false;
    if (has_witness(F->c * F->ell, u)) return false;
    if (use_ext && few_exception(u, F->c * F->ell)) return false;
    if (F->c == 2) {
      frozen_trials++;
      for (int i = 0; i < n; i++)
        if (adig[i] == 0) frozen_count[i]++;
    }
    return lift_from(F->step + 1, F->c * F->ell, u);
  }
  int a1 = F->c;
  if (depth == 0 && fix0[F->step]) a1 = 1;
  for (int a = 0; a < a1; a++) {
    int ui = F->seed[depth] + a * F->qold;
    if (ui >= F->qnew || ui % p == 0) continue;
    uint64_t g = a < F->cache_c ? F->cache[depth][a]
                                : good64(F->c * F->ell, ui, F->ts, F->nts, F->qnew);
    u[depth] = ui;
    adig[depth] = a;
    if (lift_dfs(F, depth + 1, alive & g, u, adig)) return true;
    if (timed_out) return false;
  }
  return false;
}

static bool lift_from(int step, int ell, const int *seed) {
  if (step >= nsteps) {
    if (use_ext && few_exception(seed, ell)) return false;
    hits++;
    if (nleftover < max_leftover) {
      for (int i = 0; i < n; i++) leftover_modp[nleftover][i] = seed[i] % p;
      nleftover++;
    }
    if (dump_witness) {
      fprintf(stderr, "  leftover ell=%d fewexc=%d:", ell,
              few_exception(seed, ell));
      for (int i = 0; i < n; i++) fprintf(stderr, " %d", seed[i]);
      fprintf(stderr, "\n");
    }
    return true;
  }
  lifts++;
  LiftFrame F;
  F.step = step;
  F.ell = ell;
  F.c = steps[step];
  F.qold = ell * p;
  F.qnew = F.c * ell * p;
  build_fast_times(ell, F.c, F.ts, &F.nts);
  F.cache_c = F.c > 19 ? 19 : F.c;
  memcpy(F.seed, seed, (size_t)n * sizeof(int));
  for (int i = 0; i < n; i++)
    for (int a = 0; a < F.cache_c; a++)
      F.cache[i][a] = good64(F.c * ell, seed[i] + a * F.qold, F.ts, F.nts, F.qnew);
  uint64_t alive0 = F.nts >= 64 ? ~0ULL : (F.nts == 0 ? 0ULL : ((1ULL << F.nts) - 1));
  int u[MAXN], adig[MAXN];
  return lift_dfs(&F, 0, alive0, u, adig);
}

static void fold_init(void) {
  half = (p - 1) / 2;
  bits_zero(FULL);
  memset(ndeg, 0, sizeof(ndeg));
  memset(foldmask, 0, sizeof(foldmask));
  for (int t = 0; t < half; t++) bit_set(FULL, t);
  for (int v = 1; v <= half; v++) {
    bits_zero(foldmask[v]);
    for (int t = 0; t < half; t++) {
      if ((n + 1) * dist_mod((t + 1) * v, p) < p) {
        bit_set(foldmask[v], t);
        coverers[t][ndeg[t]++] = v;
      }
    }
  }
}

/* CoverChecker coverSearchAux. Returns true iff a leftover exists. */
static bool cover_search(int rem, uint64_t *covered, uint64_t *forb,
                         int *acc, int depth) {
  if (++nodes > node_limit) { timed_out = 1; return false; }
  if (rem == 0) {
    if (!bits_eq(covered, FULL)) return false;
    return lift_from(0, 1, acc);
  }
  /* all covered already: slack assignments */
  bool allcov = bits_eq(covered, FULL);
  int best_t = -1, best_d = 1 << 30;
  if (!allcov) {
    for (int t = 0; t < half; t++) {
      if (bit_test(covered, t)) continue;
      int d = 0;
      for (int k = 0; k < ndeg[t]; k++) {
        int v = coverers[t][k];
        if (!bit_test(forb, v)) d++;
      }
      if (d == 0) return false;
      if (d < best_d) { best_d = d; best_t = t; }
    }
  }
  int cand[MAXHALF], nc = 0;
  if (allcov || rem == 1) {
    if (best_t >= 0) {
      for (int k = 0; k < ndeg[best_t]; k++) {
        int v = coverers[best_t][k];
        if (!bit_test(forb, v)) cand[nc++] = v;
      }
    } else {
      for (int v = 1; v <= half; v++)
        if (!bit_test(forb, v)) cand[nc++] = v;
    }
  } else {
    for (int k = 0; k < ndeg[best_t]; k++) {
      int v = coverers[best_t][k];
      if (!bit_test(forb, v)) cand[nc++] = v;
    }
  }
  uint64_t forb_sib[TWORDS];
  memcpy(forb_sib, forb, sizeof(forb_sib));
  for (int i = 0; i < nc; i++) {
    int v = cand[i];
    if (bit_test(forb_sib, v)) continue;
    acc[depth] = v;
    uint64_t cov2[TWORDS];
    memcpy(cov2, covered, sizeof(cov2));
    bits_or(cov2, foldmask[v]);
    /* child keeps current forb_sib (repeats allowed later); sibling forbids v */
    if (cover_search(rem - 1, cov2, forb_sib, acc, depth + 1)) return true;
    if (timed_out) return false;
    bit_set(forb_sib, v);
  }
  return false;
}

static void set_fix0_prefix(void) {
  /* fix a0=0 while the running ell is a power of 2 (CoverChecker 2-adic prefix). */
  int ell = 1;
  for (int i = 0; i < nsteps; i++) {
    fix0[i] = (steps[i] == 2 && (ell & (ell - 1)) == 0) ? 1 : 0;
    ell *= steps[i];
  }
}

static bool run_search(void) {
  fold_init();
  set_fix0_prefix();
  nodes = hits = lifts = 0;
  timed_out = 0;
  nleftover = 0;
  memset(frozen_count, 0, sizeof(frozen_count));
  frozen_trials = 0;
  int acc[MAXN];
  acc[0] = 1;
  uint64_t covered[TWORDS], forb[TWORDS];
  bits_zero(covered);
  bits_zero(forb);
  bits_or(covered, foldmask[1]);
  return cover_search(n - 1, covered, forb, acc, 1);
}

static void parse_steps(const char *s) {
  nsteps = 0;
  while (*s) {
    steps[nsteps++] = strtol((char *)s, (char **)&s, 10);
    if (*s == ',') s++;
  }
}

static int ell_of_steps(void) {
  int e = 1;
  for (int i = 0; i < nsteps; i++) e *= steps[i];
  return e;
}

static void print_result(const char *tag, int found, double dt) {
  int ell = ell_of_steps();
  const char *res = timed_out ? "timeout" : (found ? "I_nonempty" : "I_empty");
  printf("%s n=%d p=%d ell=%d ext=%d %s hits=%lld nodes=%lld lifts=%lld "
         "leftover_modp=%d frozen_trials=%d time=%.3fs\n",
         tag, n, p, ell, use_ext, res, hits, nodes, lifts, nleftover,
         frozen_trials, dt);
  if (frozen_trials > 0) {
    printf("  frozen_frac:");
    for (int i = 0; i < n; i++)
      printf(" %d=%.2f", i, (double)frozen_count[i] / frozen_trials);
    printf("\n");
  }
  fflush(stdout);
}

/* Search I(n,f,p) emptiness by a one-step lift of size f (or factor f). */
static bool search_level(int f, int ext) {
  nsteps = 1;
  steps[0] = f;
  use_ext = ext;
  return run_search();
}

static void cmd_crt(int f1, int f2) {
  clock_t t0 = clock();
  printf("# CRT n=%d p=%d f1=%d f2=%d ext=%d\n", n, p, f1, f2, use_ext);
  int ext = use_ext;
  bool a = search_level(f1, ext);
  double dt = (double)(clock() - t0) / CLOCKS_PER_SEC;
  int L1n = nleftover;
  int L1[64][MAXN];
  memcpy(L1, leftover_modp, sizeof(L1));
  print_result("  factor1", a, dt);
  if (timed_out) return;
  if (!a) {
    printf("  CRT: I(n,%d,p) empty ⇒ I(n,%d*%d,p) empty\n", f1, f1, f2);
    return;
  }
  t0 = clock();
  bool b = search_level(f2, ext);
  dt = (double)(clock() - t0) / CLOCKS_PER_SEC;
  int L2n = nleftover;
  int L2[64][MAXN];
  memcpy(L2, leftover_modp, sizeof(L2));
  print_result("  factor2", b, dt);
  if (timed_out) return;
  if (!b) {
    printf("  CRT: I(n,%d,p) empty ⇒ I(n,%d*%d,p) empty\n", f2, f1, f2);
    return;
  }
  int pairs = 0;
  for (int i = 0; i < L1n; i++)
    for (int j = 0; j < L2n; j++) {
      int ok = 1;
      for (int k = 0; k < n; k++)
        if (L1[i][k] != L2[j][k]) { ok = 0; break; }
      if (ok) pairs++;
    }
  printf("  CRT pairs agreeing mod p: %d  (sampled leftovers %d x %d)\n",
         pairs, L1n, L2n);
  if (pairs == 0)
    printf("  CRT: no compatible leftover pair in the sample ⇒ likely empty "
           "at %d (confirm with a direct chain)\n",
           f1 * f2);
}

static void cmd_survey(void) {
  struct {
    int n;
    const char *steps;
    int ps[12];
  } jobs[] = {
      {8, "3,3", {17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 0}},
      {8, "2,2,3,3", {17, 19, 23, 29, 31, 37, 41, 43, 47, 0}},
      {9, "2,5", {19, 23, 29, 31, 37, 41, 43, 47, 53, 0}},
      {9, "2,2,2,5", {19, 23, 29, 31, 37, 0}},
      {10, "2,2,2,11", {23, 29, 31, 37, 0}},
      {11, "2,2,3", {23, 29, 31, 37, 43, 0}},
      {12, "2,2,2,13", {29, 31, 37, 0}},
      {13, "2,7", {29, 31, 37, 43, 0}},
      {0, NULL, {0}},
  };
  dump_witness = 1;
  for (int j = 0; jobs[j].n; j++) {
    n = jobs[j].n;
    parse_steps(jobs[j].steps);
    printf("\n# n=%d k=%d steps=%s\n", n, n + 1, jobs[j].steps);
    for (int i = 0; jobs[j].ps[i]; i++) {
      p = jobs[j].ps[i];
      use_ext = 0;
      clock_t t0 = clock();
      bool found = run_search();
      print_result("  vanilla", found, (double)(clock() - t0) / CLOCKS_PER_SEC);
      if (found && !timed_out) {
        /* retry with few-exception — does the leftover die? */
        use_ext = 1;
        t0 = clock();
        found = run_search();
        print_result("  ext    ", found, (double)(clock() - t0) / CLOCKS_PER_SEC);
      }
      if (timed_out) {
        printf("  (stop this n: timeout)\n");
        break;
      }
    }
  }
}

int main(int argc, char **argv) {
  if (argc < 2) {
    fprintf(stderr,
            "usage:\n"
            "  %s n p steps [ext]\n"
            "  %s crt n p f1 f2 [ext]\n"
            "  %s survey\n",
            argv[0], argv[0], argv[0]);
    return 2;
  }
  if (strcmp(argv[1], "survey") == 0) {
    cmd_survey();
    return 0;
  }
  if (strcmp(argv[1], "crt") == 0) {
    if (argc < 6) return 2;
    n = atoi(argv[2]);
    p = atoi(argv[3]);
    int f1 = atoi(argv[4]), f2 = atoi(argv[5]);
    use_ext = argc >= 7 && strcmp(argv[6], "ext") == 0;
    dump_witness = 0;
    cmd_crt(f1, f2);
    return 0;
  }
  if (argc < 4) return 2;
  n = atoi(argv[1]);
  p = atoi(argv[2]);
  parse_steps(argv[3]);
  use_ext = argc >= 5 && strcmp(argv[4], "ext") == 0;
  clock_t t0 = clock();
  bool found = run_search();
  print_result("run", found, (double)(clock() - t0) / CLOCKS_PER_SEC);
  return timed_out ? 3 : 0;
}
