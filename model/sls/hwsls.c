// Hardware-faithful probSAT model for solver12 (integer weights, xorshift32, cached break counts).
// (WalkSAT mode removed from the main loop in the lag version; use git history)
// usage: hwsls file.cnf cb(<0: WalkSAT/SKC with noise -cb) maxflips seed [wbits] [cb_long: cb for clauses with > 3 literals] [alt: if > 0, switch between the two tables every alt flips] [restart unit: Luby restarts (fresh random assignment)] [lag 0/1]
// prints SAT/FAIL, flips, occurrence visits (for cycle estimates)
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <math.h>
static uint32_t s;
static inline uint32_t rnd(void){ s ^= s << 13; s ^= s >> 17; s ^= s << 5; return s; }
int main(int argc, char **argv){
  FILE *f = fopen(argv[1], "r"); double cb = atof(argv[2]); long maxf = atol(argv[3]);
  s = argc > 4 ? (uint32_t)atol(argv[4]) : 1; if (!s) s = 1;
  int wb = argc > 5 ? atoi(argv[5]) : 12;
  int nv, nc; char line[4096];
  while (fgets(line, sizeof line, f)) if (line[0] == 'p') { sscanf(line, "p cnf %d %d", &nv, &nc); break; }
  int *cl = malloc(sizeof(int) * nc * 64), *cs = malloc(sizeof(int) * (nc + 1)); int n = 0, c = 0, x; cs[0] = 0;
  while (fscanf(f, "%d", &x) == 1) { if (!x) { c++; cs[c] = n; } else cl[n++] = x; }
  nc = c;
  int L = 2 * nv + 2; int *on = calloc(L, sizeof(int)), *os = calloc(L + 1, sizeof(int)), *occ = malloc(sizeof(int) * n);
#define LI(l) ((l) > 0 ? 2 * (l) : 2 * -(l) + 1)
  for (int i = 0; i < n; i++) on[LI(cl[i])]++;
  for (int i = 0; i < L; i++) os[i + 1] = os[i] + on[i], on[i] = 0;
  for (int j = 0; j < nc; j++) for (int i = cs[j]; i < cs[j + 1]; i++) { int l = LI(cl[i]); occ[os[l] + on[l]++] = j; }
  char *a = calloc(nv + 1, 1); int *tc = calloc(nc, sizeof(int)), *cr = calloc(nc, sizeof(int)), *brk = calloc(nv + 1, sizeof(int));
  int *ul = malloc(sizeof(int) * nc), *up = malloc(sizeof(int) * nc), nu = 0;
  long ru = argc > 8 ? atol(argv[8]) : 0, rnext = 0, rk = 1, total = 0;
  long maxf0 = maxf;
restart:
  for (int j = 0; j < nc; j++) tc[j] = cr[j] = 0;
  for (int v = 0; v <= nv; v++) brk[v] = 0;
  nu = 0;
  if (ru) { /* Luby: next run length */ long k = rk++, p = 1; while (1) { long l = 1; while ((1L << l) - 1 < k) l++; if ((1L << l) - 1 == k) { p = 1L << (l - 1); break; } k -= (1L << (l - 1)) - 1; } rnext = p * ru; }
  for (int v = 1; v <= nv; v++) a[v] = rnd() & 1;
  for (int j = 0; j < nc; j++) { for (int i = cs[j]; i < cs[j + 1]; i++) { int l = cl[i]; if ((l > 0) == a[abs(l)]) { tc[j]++; cr[j] ^= abs(l); } }
    if (!tc[j]) { up[j] = nu; ul[nu++] = j; } else if (tc[j] == 1) brk[cr[j]]++; }
  double cbl = argc > 6 ? atof(argv[6]) : cb;
  uint32_t W[16], WL[16];
  for (int b = 0; b < 16; b++) { W[b] = (uint32_t)floor(((1 << wb) - 1) * pow(1 + b, -cb) + 0.5); if (!W[b]) W[b] = 1;
    WL[b] = (uint32_t)floor(((1 << wb) - 1) * pow(1 + b, -cbl) + 0.5); if (!WL[b]) WL[b] = 1; }
  long visits = 0; long alt = argc > 7 ? atol(argv[7]) : 0;
  int lag = argc > 9 ? atoi(argv[9]) : 0;   /* 1: next flip's pick (clause + weights + choice) is made
                                               before the current flip is applied (overlap model) */
  int have_p = 0, vp = 0, jp = 0; long fresh = 0;
#define PICK(J, V) do { \
    int j_ = ul[(uint64_t)rnd() * nu >> 32]; int k = cs[j_ + 1] - cs[j_]; uint32_t w[64], sum = 0; \
    for (int i_ = 0; i_ < k; i_++) { int b = brk[abs(cl[cs[j_] + i_])]; w[i_] = ((alt ? (fl / alt) & 1 : k > 3) ? WL : W)[b > 15 ? 15 : b]; sum += w[i_]; } \
    int i = 0; uint32_t r = (uint64_t)rnd() * sum >> 32; for (; i < k - 1; i++) { if (r < w[i]) break; r -= w[i]; } \
    J = j_; V = abs(cl[cs[j_] + i]); } while (0)
  for (long fl = 0; total + fl < maxf0; fl++) {
    if (!nu) { printf("SAT flips=%ld visits=%ld fresh=%ld\n", total + fl, visits, fresh); return 0; }
    if (ru && fl >= rnext) { total += fl; goto restart; }
    int j, v;
    if (have_p && tc[jp] == 0) { j = jp; v = vp; }
    else { PICK(j, v); fresh++; }
    have_p = 0;
    if (lag && nu) { PICK(jp, vp); have_p = 1; }
    (void)j;
    int tl = a[v] ? v : -v; a[v] ^= 1;
    int lf = LI(tl), lt = LI(-tl);
    for (int o = os[lt]; o < os[lt + 1]; o++) { int q = occ[o]; visits++;
      if (tc[q] == 0) { int m = up[q]; ul[m] = ul[--nu]; up[ul[m]] = m; brk[v]++; }
      else if (tc[q] == 1) brk[cr[q]]--;
      tc[q]++; cr[q] ^= v; }
    for (int o = os[lf]; o < os[lf + 1]; o++) { int q = occ[o]; visits++;
      tc[q]--; cr[q] ^= v;
      if (tc[q] == 0) { up[q] = nu; ul[nu++] = q; brk[v]--; }
      else if (tc[q] == 1) brk[cr[q]]++; }
  }
  printf("FAIL nu=%d visits=%ld\n", nu, visits); return 0;
}
