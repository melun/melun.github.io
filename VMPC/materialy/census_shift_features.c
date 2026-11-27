/* Exhaustive census of shift-aware local features of VMPC1 for one size n.
 *
 * P runs over all n! permutations, S(x) = x+1 mod n, Q(x) = P[(P[P[x]]+1) mod n]
 * (Q = P S P^2, right to left), and H_u is the edge hit at label u, which
 * holds exactly when P^3(u) = u (VMPCSuccessor.lean, hit_iff).
 *
 * Printed counts, all over the n! inputs:
 *   q0 d N         #P with Q(0) = d
 *   tab u d N      #P with Q(0) = d and H_u, for u = -3..3 (labels mod n)
 *   run w N NA NH  #P whose successor run ending at 0 has length >= w,
 *                  i.e. Q(-k) = -k+1 for k = 1..w (H0 = Q S^-1 fixes
 *                  -w+1..0); NA of them with P(0) = 0, NH of them with H_0.
 *   pair F1 N NH   #P with Q(-1) = 0 and Q(0) = -2, and those with H_0
 *   pair F2 N NH   #P with Q(-1) = 0 and Q(1) = -1, and those with H_0
 *
 * Build and run (one thread per value of P[0]):
 *   cc -O2 -o census_shift_features census_shift_features.c -lpthread
 *   ./census_shift_features 11
 * The rows for n = 11..13 are embedded in check_shift_features.py.
 */
#include <pthread.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

#define MAXN 16
#define WMAX 6
#define UMIN (-3)
#define UMAX 3
#define NU (UMAX - UMIN + 1)

static int n;

struct job {
    int first;
    uint64_t q0[MAXN];
    uint64_t tab[NU][MAXN];
    uint64_t run[WMAX + 1], runA[WMAX + 1], runH[WMAX + 1];
    uint64_t pair[2], pairH[2];
};

static void *work(void *arg) {
    struct job *job = arg;
    int p[MAXN], c[MAXN], next[MAXN], lab[NU];
    for (int v = 0; v < n; v++) next[v] = (v + 1) % n;
    for (int i = 0; i < NU; i++) lab[i] = ((UMIN + i) % n + n) % n;
    p[0] = job->first;
    for (int v = 0, i = 1; v < n; v++)
        if (v != job->first) p[i++] = v;
    int m = n - 1, *a = p + 1;
    for (int i = 0; i < m; i++) c[i] = 0;

    for (;;) {
        int d = p[next[p[p[0]]]];
        job->q0[d]++;
        for (int i = 0; i < NU; i++) {
            int u = lab[i];
            if (p[p[p[u]]] == u) job->tab[i][d]++;
        }
        int w = 0;
        while (w < WMAX) {
            int y = (n - w - 1) % n, target = (n - w) % n;
            if (p[next[p[p[y]]]] != target) break;
            w++;
        }
        if (w) {
            int fixed0 = p[0] == 0, hit0 = p[p[p[0]]] == 0;
            for (int k = 1; k <= w; k++) {
                job->run[k]++;
                job->runA[k] += fixed0;
                job->runH[k] += hit0;
            }
            if (d == n - 2) {                       /* F1: Q(0) = -2 */
                job->pair[0]++;
                job->pairH[0] += hit0;
            }
            if (p[next[p[p[1]]]] == n - 1) {        /* F2: Q(1) = -1 */
                job->pair[1]++;
                job->pairH[1] += hit0;
            }
        }
        /* Heap's algorithm on positions 1..n-1 */
        int i = 0;
        while (i < m && c[i] >= i) c[i++] = 0;
        if (i >= m) break;
        int j = (i % 2 == 0) ? 0 : c[i];
        int tmp = a[j]; a[j] = a[i]; a[i] = tmp;
        c[i]++;
    }
    return NULL;
}

int main(int argc, char **argv) {
    n = argc > 1 ? atoi(argv[1]) : 11;
    if (n < WMAX + 2 || n > MAXN) {
        fprintf(stderr, "n must be between %d and %d\n", WMAX + 2, MAXN);
        return 1;
    }
    static struct job jobs[MAXN];
    pthread_t threads[MAXN];
    for (int v = 0; v < n; v++) {
        jobs[v].first = v;
        pthread_create(&threads[v], NULL, work, &jobs[v]);
    }
    static struct job sum;
    for (int v = 0; v < n; v++) {
        pthread_join(threads[v], NULL);
        for (int d = 0; d < n; d++) {
            sum.q0[d] += jobs[v].q0[d];
            for (int i = 0; i < NU; i++) sum.tab[i][d] += jobs[v].tab[i][d];
        }
        for (int k = 1; k <= WMAX; k++) {
            sum.run[k] += jobs[v].run[k];
            sum.runA[k] += jobs[v].runA[k];
            sum.runH[k] += jobs[v].runH[k];
        }
        for (int f = 0; f < 2; f++) {
            sum.pair[f] += jobs[v].pair[f];
            sum.pairH[f] += jobs[v].pairH[f];
        }
    }
    printf("n %d\n", n);
    for (int d = 0; d < n; d++) printf("q0 %d %llu\n", d, (unsigned long long)sum.q0[d]);
    for (int i = 0; i < NU; i++)
        for (int d = 0; d < n; d++)
            printf("tab %d %d %llu\n", UMIN + i, d, (unsigned long long)sum.tab[i][d]);
    for (int k = 1; k <= WMAX; k++)
        printf("run %d %llu %llu %llu\n", k, (unsigned long long)sum.run[k],
               (unsigned long long)sum.runA[k], (unsigned long long)sum.runH[k]);
    for (int f = 0; f < 2; f++)
        printf("pair F%d %llu %llu\n", f + 1, (unsigned long long)sum.pair[f],
               (unsigned long long)sum.pairH[f]);
    return 0;
}
