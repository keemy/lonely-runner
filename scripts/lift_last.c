/* Last-step fiber lift: seeds at ell, multiplier c, n coordinates.
   Compile: cc -O3 -o lift_last scripts/lift_last.c
   This is a timing prototype, not the Lean proof. */
#include <stdio.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
#include <stdbool.h>

#define MAXN 8
#define MAXWORDS 80
#define MAXQ 4096

static int nbits, nwords;
static uint64_t fullmask[MAXWORDS];
static uint64_t masks[MAXQ][MAXWORDS];
static int pop_cache[MAXQ];

static int popu(const uint64_t *w) {
  int s = 0;
  for (int i = 0; i < nwords; i++) s += __builtin_popcountll(w[i]);
  return s;
}

static void or_into(uint64_t *dst, const uint64_t *src) {
  for (int i = 0; i < nwords; i++) dst[i] |= src[i];
}

static bool is_full(const uint64_t *w) {
  for (int i = 0; i < nwords; i++) if (w[i] != fullmask[i]) return false;
  return true;
}

static int gcd_int(int a, int b) {
  while (b) { int t = b; b = a % b; a = t; }
  return a < 0 ? -a : a;
}

static bool gcd_coprime(const int *v, int n, int mod) {
  for (int skip = 0; skip < n; skip++) {
    int g = 0;
    for (int i = 0; i < n; i++) if (i != skip) g = gcd_int(g, v[i]);
    if (gcd_int(g, mod) != 1) return false;
  }
  return true;
}

static int n, c, ell, p, q, nq;
static int seed[MAXN];
static int max_new;
static long long nodes, found;

static bool dfs(int depth, uint64_t *covered, int *u) {
  nodes++;
  if (depth == n) {
    if (!is_full(covered)) return false;
    if (!gcd_coprime(u, n, nq)) return false;
    found++;
    return true;
  }
  int left = n - depth;
  int unc = nbits - popu(covered);
  if (unc > left * max_new) return false;
  for (int a = 0; a < c; a++) {
    int ui = seed[depth] + a * q;
    if (ui >= nq || ui % p == 0) continue;
    uint64_t nxt[MAXWORDS];
    memcpy(nxt, covered, nwords * sizeof(uint64_t));
    or_into(nxt, masks[ui]);
    u[depth] = ui;
    if (dfs(depth + 1, nxt, u)) return true;
  }
  return false;
}

static void make_masks(int N, int Q) {
  nbits = Q;
  nwords = (Q + 63) >> 6;
  memset(fullmask, 0, sizeof(fullmask));
  for (int t = 0; t < Q; t++) fullmask[t >> 6] |= 1ULL << (t & 63);
  max_new = 0;
  for (int x = 0; x < Q; x++) {
    memset(masks[x], 0, nwords * sizeof(uint64_t));
    if (x % p == 0) { pop_cache[x] = 0; continue; }
    for (int t = 0; t < Q; t++) {
      int r = (int)((1LL * t * x) % Q);
      int d = r < Q - r ? r : Q - r;
      if (!(Q <= (N + 1) * d)) {
        masks[x][t >> 6] |= 1ULL << (t & 63);
      }
    }
    pop_cache[x] = popu(masks[x]);
    if (pop_cache[x] > max_new) max_new = pop_cache[x];
  }
}

int main(int argc, char **argv) {
  /* Prototype: generate ell=8 seeds for n=6 p=41 via naive combo then count last lift.
     Too heavy to include here; just time one synthetic worst seed at last step. */
  n = 6; p = 41; ell = 8; c = 7;
  q = ell * p;
  nq = c * ell * p;
  make_masks(n, nq);
  printf("nq=%d nwords=%d max_new=%d\n", nq, nwords, max_new);
  /* dummy seed in B(ell,p) */
  for (int i = 0; i < n; i++) seed[i] = i + 1;
  uint64_t covered[MAXWORDS] = {0};
  int u[MAXN];
  found = 0; nodes = 0;
  bool hit = dfs(0, covered, u);
  printf("hit=%d found=%lld nodes=%lld\n", hit, found, nodes);
  return 0;
}
