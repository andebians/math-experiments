// Exact maximum Manhattan-length Hamiltonian path on a box [n1]x...x[nr] by Held-Karp DP over subsets.
// Independent of any structural theory: uses raw L1 distances only.
// Usage: ./heldkarp n1 n2 ... nr      (N = prod n_i <= 27)
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
int main(int argc, char **argv) {
    int r = argc - 1, dims[8], N = 1;
    for (int i = 0; i < r; i++) { dims[i] = atoi(argv[i + 1]); N *= dims[i]; }
    if (N > 27) { fprintf(stderr, "N too large\n"); return 1; }
    int coord[32][8];
    for (int v = 0; v < N; v++) { int x = v; for (int i = 0; i < r; i++) { coord[v][i] = x % dims[i]; x /= dims[i]; } }
    static int d[32][32];
    for (int u = 0; u < N; u++) for (int v = 0; v < N; v++) { int s = 0; for (int i = 0; i < r; i++) s += abs(coord[u][i] - coord[v][i]); d[u][v] = s; }
    size_t total = ((size_t)1 << N) * (size_t)N;
    uint16_t *dp = (uint16_t *)calloc(total, sizeof(uint16_t));
    if (!dp) { fprintf(stderr, "alloc failed\n"); return 1; }
    uint32_t full = (N == 32) ? 0xFFFFFFFFu : (((uint32_t)1 << N) - 1);
    for (uint32_t mask = 1; mask <= full; mask++) {
        uint16_t *row = dp + (size_t)mask * N;
        uint32_t rem = full & ~mask;
        if (!rem) break;
        uint32_t m = mask;
        while (m) {
            int last = __builtin_ctz(m); m &= m - 1;
            int base = row[last];
            uint32_t q = rem;
            const int *dl = d[last];
            while (q) {
                int nx = __builtin_ctz(q); q &= q - 1;
                uint16_t *cell = dp + (size_t)(mask | ((uint32_t)1 << nx)) * N + nx;
                int val = base + dl[nx];
                if (val > *cell) *cell = (uint16_t)val;
            }
        }
    }
    int best = 0; uint16_t *row = dp + (size_t)full * N;
    for (int v = 0; v < N; v++) if (row[v] > best) best = row[v];
    for (int i = 0; i < r; i++) printf("%d%s", dims[i], i + 1 < r ? "x" : "");
    printf(" N=%d M=%d\n", N, best);
    free(dp);
    return 0;
}
