
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <math.h>

/* Held-Karp DP over subsets, ADAPTED FROM code/heldkarp.c of
   math-experiments.bernhard.im/experiments/001: the loop over masks and set
   bits, the uint16_t table, the coordinate decoding, the L1 distance matrix
   and the N <= 27 limit are that file's structure, re-typed with different
   variable names.  The printing is rewritten to carry the formula.  Added
   here: the formula column (S, k, c), the MATCH verdict, and the box name on
   the too-large line.
   Maximum total L1 (Manhattan) length of a Hamiltonian path that visits every
   vertex of the box [n1]x..x[nr] exactly once.
   dp[mask][v] = max length of a path using exactly mask, ending at v. */
int main(int argc, char **argv){
    int r = argc-1;
    if(r < 1){ fprintf(stderr,"usage: hk n1 .. nr\n"); return 1; }
    int d[8]; long long N = 1;
    for(int i=0;i<r;i++){ d[i]=atoi(argv[i+1]); if(d[i]<1){fprintf(stderr,"bad dim\n");return 1;} N*=d[i]; }
    if(N > 27){
        for(int i=0;i<r;i++) printf("%d%s", d[i], i+1<r ? "x" : "");
        printf("  N=%lld too large (max 27)\n", N);
        return 2;
    }
    int n = (int)N;
    int (*c)[8] = malloc(sizeof(int)*8*n);
    for(int v=0; v<n; v++){ int x=v; for(int i=0;i<r;i++){ c[v][i]=x % d[i]; x/=d[i]; } }
    int (*dist) = malloc(sizeof(int)*n*n);
    for(int u=0;u<n;u++) for(int v=0;v<n;v++){ int s=0; for(int i=0;i<r;i++) s += abs(c[u][i]-c[v][i]); dist[u*n+v]=s; }

    size_t states = ((size_t)1)<<n;
    uint16_t *dp = calloc(states*(size_t)n, sizeof(uint16_t));
    if(!dp){ fprintf(stderr,"alloc failed for %zu states\n", states); return 3; }
    uint32_t full = (uint32_t)(states-1);
    for(uint32_t mask=1; mask<full; mask++){
        uint16_t *row = dp + (size_t)mask*n;
        uint32_t rest = full & ~mask;
        uint32_t m = mask;
        while(m){
            int last = __builtin_ctz(m); m &= m-1;
            uint16_t best = row[last];
            uint32_t q = rest;
            const int *dl = dist + (size_t)last*n;
            while(q){
                int nx = __builtin_ctz(q); q &= q-1;
                uint16_t *cell = dp + ((size_t)(mask | (1u<<nx)))*n + nx;
                uint16_t cand = (uint16_t)(best + dl[nx]);
                if(cand > *cell) *cell = cand;
            }
        }
    }
    int best=0;
    uint16_t *row = dp + (size_t)full*n;
    for(int v=0;v<n;v++) if(row[v]>best) best=row[v];

    /* formula from the note: M = S - c */
    double S=0; int k=0;
    for(int i=0;i<r;i++){ long long mu = N/d[i]; int fl = (d[i]*d[i])/2; S += (double)mu*fl; if(d[i]%2==0) k++; }
    int cc;
    if(k==0) cc=1;
    else if(r==2 && d[0]==2 && d[1]%2==1) cc=2;
    else if(r==2 && d[1]==2 && d[0]%2==1) cc=2;
    else cc = k + (1<<(k-1)) - 1;
    long long pred = (long long)S - cc;
    printf("%d", d[0]); for(int i=1;i<r;i++) printf("x%d", d[i]);
    printf("  N=%d  DP=%d  S=%.0f k=%d c=%d pred=%lld  %s\n",
           n, best, S, k, cc, pred, (pred==best? "MATCH":"*** MISMATCH ***"));
    free(dp); free(dist); free(c);
    return 0;
}
