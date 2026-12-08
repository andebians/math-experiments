/* Referee's own Held-Karp for the maximum-length Hamiltonian path of a box
 * [n_1] x ... x [n_r] under the Manhattan metric.  Uses only |x-y| on the
 * original coordinates.  Optionally also counts the orderings that attain the
 * maximum (flag -c as first argument).
 *
 * usage: hk [-c] n1 n2 ... nr
 * output: one line "N max [count]"
 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>

int main(int argc, char **argv) {
    int count = 0, a0 = 1;
    if (argc > 1 && strcmp(argv[1], "-c") == 0) { count = 1; a0 = 2; }
    int r = argc - a0;
    if (r < 1) { fprintf(stderr, "usage\n"); return 2; }
    int n[32];
    long N = 1;
    for (int i = 0; i < r; i++) { n[i] = atoi(argv[a0 + i]); N *= n[i]; }
    if (N > 27) { fprintf(stderr, "N too large\n"); return 2; }
    /* coordinates, mixed radix, values 1..n_i */
    int co[32][32];
    for (int v = 0; v < N; v++) {
        int t = v;
        for (int i = 0; i < r; i++) { co[v][i] = t % n[i] + 1; t /= n[i]; }
    }
    static int d[32][32];
    for (int u = 0; u < N; u++)
        for (int v = 0; v < N; v++) {
            int s = 0;
            for (int i = 0; i < r; i++) s += abs(co[u][i] - co[v][i]);
            d[u][v] = s;
        }
    size_t M = (size_t)1 << N;
    uint16_t *f = calloc(M * N, sizeof(uint16_t));
    uint64_t *c = NULL;
    if (!f) { fprintf(stderr, "alloc\n"); return 3; }
    if (count) {
        c = calloc(M * N, sizeof(uint64_t));
        if (!c) { fprintf(stderr, "alloc\n"); return 3; }
        for (int v = 0; v < N; v++) c[((size_t)1 << v) * N + v] = 1;
    }
    uint32_t full = (uint32_t)(M - 1);
    for (uint32_t mask = 1; mask < M; mask++) {
        uint16_t *row = f + (size_t)mask * N;
        uint32_t rem0 = full & ~mask;
        uint32_t lm = mask;
        while (lm) {
            int last = __builtin_ctz(lm);
            lm &= lm - 1;
            unsigned cur = row[last];
            uint32_t rem = rem0;
            const int *dl = d[last];
            if (!count) {
                while (rem) {
                    int nx = __builtin_ctz(rem);
                    rem &= rem - 1;
                    size_t idx = (size_t)(mask | (1u << nx)) * N + nx;
                    unsigned val = cur + dl[nx];
                    if (val > f[idx]) f[idx] = (uint16_t)val;
                }
            } else {
                uint64_t cc = c[(size_t)mask * N + last];
                while (rem) {
                    int nx = __builtin_ctz(rem);
                    rem &= rem - 1;
                    size_t idx = (size_t)(mask | (1u << nx)) * N + nx;
                    unsigned val = cur + dl[nx];
                    if (val > f[idx]) { f[idx] = (uint16_t)val; c[idx] = cc; }
                    else if (val == f[idx]) c[idx] += cc;
                }
            }
        }
    }
    unsigned best = 0;
    for (int v = 0; v < N; v++) if (f[(size_t)full * N + v] > best) best = f[(size_t)full * N + v];
    if (count) {
        uint64_t tot = 0;
        for (int v = 0; v < N; v++) if (f[(size_t)full * N + v] == best) tot += c[(size_t)full * N + v];
        printf("%ld %u %llu\n", N, best, (unsigned long long)tot);
    } else {
        printf("%ld %u\n", N, best);
    }
    return 0;
}
