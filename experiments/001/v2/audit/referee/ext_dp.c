/* Referee's exact test of Theorem 'ext' by two independent subset dynamic programmes.
 *
 *  DP 1 (Held-Karp with counting): M = maximum length, nopt = number of orderings of length M.
 *  DP 2: number ncond of orderings that satisfy the conditions of Theorem 'ext' exactly as
 *        stated in the note, together with the minimum and maximum length among them.
 *
 *  If minlen = maxlen = M and ncond = nopt, then the set of orderings satisfying the conditions
 *  is exactly the set of optimal orderings (both directions of the theorem).
 *
 *  Definitions (from the note): x_i(v) = 2 v_i - n_i - 1, w(v) = sum |x_i(v)|, central <=> w = k,
 *  clash i <=> x_i(u) x_i(v) > 0, lambda = sum over clashes of min(|x_i(u)|,|x_i(v)|),
 *  class(v) = {sigma(v), -sigma(v)}, sigma = signs on the even sides.
 *  (a) k>=1, not 2 x odd: (E1) both ends central, (E2) exactly 2^(k-1)-1 steps join different
 *      classes, (E3) same-class steps have lambda = 0, (E4) different-class steps have lambda = 1.
 *  (b) k = 0: all steps loss-free and {w(v_1), w(v_N)} = {0,2}.
 *  (c) 2 x odd: all steps loss-free and {w(v_1), w(v_N)} = {1,3}.
 *
 *  usage: ext_dp n1 ... nr      (N <= 20)
 *  output: N k case M nopt ncond minlen maxlen
 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>

#define MAXN 20

int main(int argc, char **argv) {
    int r = argc - 1;
    int n[32];
    long N = 1;
    for (int i = 0; i < r; i++) { n[i] = atoi(argv[1 + i]); N *= n[i]; }
    if (r < 1 || N > MAXN) { fprintf(stderr, "bad input\n"); return 2; }
    int co[MAXN][32], X[MAXN][32], W[MAXN];
    int k = 0;
    for (int i = 0; i < r; i++) if (n[i] % 2 == 0) k++;
    for (int v = 0; v < N; v++) {
        int t = v; W[v] = 0;
        for (int i = 0; i < r; i++) {
            co[v][i] = t % n[i] + 1; t /= n[i];
            X[v][i] = 2 * co[v][i] - n[i] - 1;
            W[v] += abs(X[v][i]);
        }
    }
    static int d[MAXN][MAXN], lam[MAXN][MAXN], same[MAXN][MAXN];
    for (int u = 0; u < N; u++) for (int v = 0; v < N; v++) {
        int s = 0, l = 0;
        int eq = 1, opp = 1; /* sigma(u) == sigma(v) ? sigma(u) == -sigma(v) ? */
        for (int i = 0; i < r; i++) {
            s += abs(co[u][i] - co[v][i]);
            if (X[u][i] * X[v][i] > 0) {
                int a = abs(X[u][i]), b = abs(X[v][i]);
                l += a < b ? a : b;
            }
            if (n[i] % 2 == 0) {
                int su = X[u][i] > 0, sv = X[v][i] > 0;
                if (su != sv) eq = 0;
                if (su == sv) opp = 0;
            }
        }
        d[u][v] = s; lam[u][v] = l; same[u][v] = (eq || opp);
    }
    int twoodd = 0;
    if (r == 2 && k == 1 && (n[0] == 2 || n[1] == 2)) twoodd = 1;
    int cas = (k == 0) ? 'b' : (twoodd ? 'c' : 'a');

    size_t M = (size_t)1 << N;
    uint32_t full = (uint32_t)(M - 1);

    /* ---------------- DP 1 ---------------- */
    uint16_t *f = calloc(M * N, sizeof(uint16_t));
    uint64_t *c = calloc(M * N, sizeof(uint64_t));
    if (!f || !c) { fprintf(stderr, "alloc\n"); return 3; }
    for (int v = 0; v < N; v++) c[((size_t)1 << v) * N + v] = 1;
    for (uint32_t mask = 1; mask < M; mask++) {
        uint32_t rem0 = full & ~mask, lm = mask;
        while (lm) {
            int last = __builtin_ctz(lm); lm &= lm - 1;
            unsigned cur = f[(size_t)mask * N + last];
            uint64_t cc = c[(size_t)mask * N + last];
            uint32_t rem = rem0;
            while (rem) {
                int nx = __builtin_ctz(rem); rem &= rem - 1;
                size_t idx = (size_t)(mask | (1u << nx)) * N + nx;
                unsigned val = cur + d[last][nx];
                if (val > f[idx]) { f[idx] = (uint16_t)val; c[idx] = cc; }
                else if (val == f[idx]) c[idx] += cc;
            }
        }
    }
    unsigned best = 0; uint64_t nopt = 0;
    for (int v = 0; v < N; v++) if (f[(size_t)full * N + v] > best) best = f[(size_t)full * N + v];
    for (int v = 0; v < N; v++) if (f[(size_t)full * N + v] == best) nopt += c[(size_t)full * N + v];
    free(f); free(c);

    /* ---------------- DP 2 ---------------- */
    int E;            /* size of the extra index */
    int smax = 0;
    int wlo = 0, whi = 0;
    if (cas == 'a') { smax = (1 << (k - 1)) - 1; E = smax + 1; }
    else { E = 2; if (cas == 'b') { wlo = 0; whi = 2; } else { wlo = 1; whi = 3; } }
    size_t tot = M * N * E;
    uint64_t *g = calloc(tot, sizeof(uint64_t));
    uint16_t *mn = malloc(tot * sizeof(uint16_t));
    uint16_t *mx = calloc(tot, sizeof(uint16_t));
    if (!g || !mn || !mx) { fprintf(stderr, "alloc2\n"); return 3; }
    memset(mn, 0xff, tot * sizeof(uint16_t));
#define IDX(mask, v, e) (((size_t)(mask) * N + (v)) * E + (e))
    for (int v = 0; v < N; v++) {
        if (cas == 'a') {
            if (W[v] == k) { size_t i = IDX((size_t)1 << v, v, 0); g[i] = 1; mn[i] = 0; mx[i] = 0; }
        } else {
            if (W[v] == wlo) { size_t i = IDX((size_t)1 << v, v, 0); g[i] = 1; mn[i] = 0; mx[i] = 0; }
            if (W[v] == whi) { size_t i = IDX((size_t)1 << v, v, 1); g[i] = 1; mn[i] = 0; mx[i] = 0; }
        }
    }
    for (uint32_t mask = 1; mask < M; mask++) {
        uint32_t rem0 = full & ~mask, lm = mask;
        while (lm) {
            int last = __builtin_ctz(lm); lm &= lm - 1;
            for (int e = 0; e < E; e++) {
                size_t i0 = IDX(mask, last, e);
                uint64_t cc = g[i0];
                if (!cc) continue;
                uint32_t rem = rem0;
                while (rem) {
                    int nx = __builtin_ctz(rem); rem &= rem - 1;
                    int e2 = e;
                    if (cas == 'a') {
                        if (same[last][nx]) { if (lam[last][nx] != 0) continue; }
                        else { if (lam[last][nx] != 1) continue; e2 = e + 1; if (e2 > smax) continue; }
                    } else {
                        if (lam[last][nx] != 0) continue;
                    }
                    size_t i1 = IDX(mask | (1u << nx), nx, e2);
                    g[i1] += cc;
                    unsigned a = mn[i0] + d[last][nx], b = mx[i0] + d[last][nx];
                    if (a < mn[i1]) mn[i1] = (uint16_t)a;
                    if (b > mx[i1]) mx[i1] = (uint16_t)b;
                }
            }
        }
    }
    uint64_t ncond = 0; unsigned lo = 0xffff, hi = 0;
    for (int v = 0; v < N; v++) {
        for (int e = 0; e < E; e++) {
            size_t i = IDX(full, v, e);
            if (!g[i]) continue;
            int okend;
            if (cas == 'a') okend = (W[v] == k && e == smax);
            else okend = (e == 0) ? (W[v] == whi) : (W[v] == wlo);
            if (!okend) continue;
            ncond += g[i];
            if (mn[i] < lo) lo = mn[i];
            if (mx[i] > hi) hi = mx[i];
        }
    }
    printf("%ld %d %c %u %llu %llu %u %u\n", N, k, cas, best, (unsigned long long)nopt,
           (unsigned long long)ncond, lo, hi);
    return 0;
}
