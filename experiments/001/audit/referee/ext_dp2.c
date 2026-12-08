/* Variant of ext_dp.c for N <= 24 with smaller memory.
 *
 * Differences to ext_dp.c:
 *  - (E2) is enforced in its reformulated version stated in the note ("for every class the
 *    vertices of this class are consecutive"): a step to another class is allowed only if all
 *    vertices of the class that is left have been visited.
 *  - cases (b), (c): two passes (start with the smaller weight / with the larger weight).
 *  - all additions of counts are checked for 64-bit overflow.
 *
 * usage: ext_dp2 n1 ... nr
 * output: N k case M nopt ncond minlen maxlen
 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>

#define MAXN 24

static void addck(uint64_t *a, uint64_t b) {
    if (__builtin_add_overflow(*a, b, a)) { fprintf(stderr, "64-bit overflow\n"); exit(4); }
}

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
    static uint32_t clsmask[MAXN];
    for (int u = 0; u < N; u++) for (int v = 0; v < N; v++) {
        int s = 0, l = 0;
        int eq = 1, opp = 1;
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
        if (same[u][v]) clsmask[u] |= (1u << v);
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
                else if (val == f[idx]) addck(&c[idx], cc);
            }
        }
    }
    unsigned best = 0; uint64_t nopt = 0;
    for (int v = 0; v < N; v++) if (f[(size_t)full * N + v] > best) best = f[(size_t)full * N + v];
    for (int v = 0; v < N; v++) if (f[(size_t)full * N + v] == best) addck(&nopt, c[(size_t)full * N + v]);
    free(f); free(c);

    /* ---------------- DP 2 ---------------- */
    size_t tot = M * N;
    uint64_t *g = malloc(tot * sizeof(uint64_t));
    uint16_t *mn = malloc(tot * sizeof(uint16_t));
    uint16_t *mx = malloc(tot * sizeof(uint16_t));
    if (!g || !mn || !mx) { fprintf(stderr, "alloc2\n"); return 3; }
    uint64_t ncond = 0; unsigned lo = 0xffff, hi = 0;
    int npass = (cas == 'a') ? 1 : 2;
    int wlo = (cas == 'b') ? 0 : 1, whi = (cas == 'b') ? 2 : 3;
    for (int pass = 0; pass < npass; pass++) {
        int wstart, wend;
        if (cas == 'a') { wstart = k; wend = k; }
        else if (pass == 0) { wstart = wlo; wend = whi; }
        else { wstart = whi; wend = wlo; }
        memset(g, 0, tot * sizeof(uint64_t));
        memset(mn, 0xff, tot * sizeof(uint16_t));
        memset(mx, 0, tot * sizeof(uint16_t));
        for (int v = 0; v < N; v++) if (W[v] == wstart) {
            size_t i = ((size_t)1 << v) * N + v; g[i] = 1; mn[i] = 0; mx[i] = 0;
        }
        for (uint32_t mask = 1; mask < M; mask++) {
            uint32_t rem0 = full & ~mask, lm = mask;
            while (lm) {
                int last = __builtin_ctz(lm); lm &= lm - 1;
                size_t i0 = (size_t)mask * N + last;
                uint64_t cc = g[i0];
                if (!cc) continue;
                int class_done = ((clsmask[last] & ~mask) == 0);
                uint32_t rem = rem0;
                while (rem) {
                    int nx = __builtin_ctz(rem); rem &= rem - 1;
                    if (cas == 'a') {
                        if (same[last][nx]) { if (lam[last][nx] != 0) continue; }
                        else { if (lam[last][nx] != 1) continue; if (!class_done) continue; }
                    } else {
                        if (lam[last][nx] != 0) continue;
                    }
                    size_t i1 = (size_t)(mask | (1u << nx)) * N + nx;
                    addck(&g[i1], cc);
                    unsigned a = mn[i0] + d[last][nx], b = mx[i0] + d[last][nx];
                    if (a < mn[i1]) mn[i1] = (uint16_t)a;
                    if (b > mx[i1]) mx[i1] = (uint16_t)b;
                }
            }
        }
        for (int v = 0; v < N; v++) {
            size_t i = (size_t)full * N + v;
            if (!g[i] || W[v] != wend) continue;
            addck(&ncond, g[i]);
            if (mn[i] < lo) lo = mn[i];
            if (mx[i] > hi) hi = mx[i];
        }
    }
    printf("%ld %d %c %u %llu %llu %u %u\n", N, k, cas, best, (unsigned long long)nopt,
           (unsigned long long)ncond, lo, hi);
    return 0;
}
