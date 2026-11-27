/* Exhaustive census for the aggregation question (VMPC-aggregation.txt).
 *
 * P runs over all n! permutations, S(x) = x+1 mod n, Q(x) = P[(P[P[x]]+1) mod n]
 * (Q = P S P^2, right to left), T = P S P^-1 and H0 = Q S^-1.
 *
 * Local view at 0 (radius 1, visibility R = 2).  For i = -1, 0, 1 the value
 * Q(i) is recorded as its signed offset from 0 when that lies in [-R, R]
 * and as "far" otherwise; for two far values the signed difference is
 * recorded when it lies in [-R, R].  A local rule guesses T(0) from the view
 * by one of 20 descriptions: a label j in [-R, R], or Q(i) + j with
 * i in {-1, 0, 1} and j in [-R, R].
 *
 * Output lines:
 *   view code N NA c_0 ... c_19   for every view with N > 0: N inputs, NA of
 *                                 them with P(0) = 0, c_d of them where
 *                                 description d equals T(0)
 *   joint h p N                   #P with h fixed points of H0, p of P
 * Description order: d = 0..4 are labels -2..2; d = 5 + 5(i+1) + (j+2) is
 * Q(i) + j.  The view code is a base-7 number with six digits: three value
 * digits, then the three pairs (-1,0), (-1,1), (0,1).
 *
 * Build and run (one thread per value of P[0]):
 *   cc -O2 -o census_aggregation census_aggregation.c -lpthread
 *   ./census_aggregation 12 > aggregation-n12.log
 */
#include <pthread.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define MAXN 16
#define R 2
#define B (2 * R + 3)
#define NCODE (B * B * B * B * B * B)
#define ND (2 * R + 1 + 3 * (2 * R + 1))

static int n;

struct job {
    int first;
    uint64_t *total, *fixA, *hit;          /* hit[code * ND + d] */
    uint64_t joint[MAXN + 1][MAXN + 1];
};

static int signed_off(int v) {             /* representative in (-n/2, n/2] */
    int d = v % n;
    if (d > n / 2) d -= n;
    return d;
}

static void *work(void *arg) {
    struct job *job = arg;
    int p[MAXN], c[MAXN], next[MAXN], q[MAXN];
    for (int v = 0; v < n; v++) next[v] = (v + 1) % n;
    p[0] = job->first;
    for (int v = 0, i = 1; v < n; v++)
        if (v != job->first) p[i++] = v;
    int m = n - 1, *a = p + 1;
    for (int i = 0; i < m; i++) c[i] = 0;

    for (;;) {
        for (int y = 0; y < n; y++) q[y] = p[next[p[p[y]]]];
        int inv0 = 0;
        while (p[inv0] != 0) inv0++;
        int t0 = p[next[inv0]];
        int vals[3] = {q[n - 1], q[0], q[1]};
        int digit[6], far[3];
        for (int i = 0; i < 3; i++) {
            int off = signed_off(vals[i]);
            far[i] = off < -R || off > R;
            digit[i] = far[i] ? 2 * R + 1 : off + R;
        }
        const int pr[3][2] = {{0, 1}, {0, 2}, {1, 2}};
        for (int k = 0; k < 3; k++) {
            int i = pr[k][0], j = pr[k][1];
            if (far[i] && far[j]) {
                int diff = signed_off(vals[j] - vals[i] + n);
                digit[3 + k] = (diff < -R || diff > R) ? 2 * R + 1 : diff + R;
            } else {
                digit[3 + k] = 2 * R + 2;
            }
        }
        int code = 0;
        for (int k = 0; k < 6; k++) code = code * B + digit[k];
        job->total[code]++;
        if (p[0] == 0) job->fixA[code]++;
        uint64_t *h = job->hit + (size_t)code * ND;
        for (int j = -R; j <= R; j++)
            if (((j % n) + n) % n == t0) h[j + R]++;
        for (int i = 0; i < 3; i++)
            for (int j = -R; j <= R; j++)
                if (((vals[i] + j) % n + n) % n == t0) h[2 * R + 1 + (2 * R + 1) * i + (j + R)]++;
        int fh = 0, fp = 0;
        for (int y = 0; y < n; y++) {
            if (q[(y + n - 1) % n] == y) fh++;
            if (p[y] == y) fp++;
        }
        job->joint[fh][fp]++;

        int i = 0;                          /* Heap's algorithm on positions 1..n-1 */
        while (i < m && c[i] >= i) c[i++] = 0;
        if (i >= m) break;
        int jj = (i % 2 == 0) ? 0 : c[i];
        int tmp = a[jj]; a[jj] = a[i]; a[i] = tmp;
        c[i]++;
    }
    return NULL;
}

int main(int argc, char **argv) {
    n = argc > 1 ? atoi(argv[1]) : 10;
    if (n < 2 * R + 4 || n > MAXN) {
        fprintf(stderr, "n must be between %d and %d\n", 2 * R + 4, MAXN);
        return 1;
    }
    static struct job jobs[MAXN];
    pthread_t threads[MAXN];
    for (int v = 0; v < n; v++) {
        jobs[v].first = v;
        jobs[v].total = calloc(NCODE, sizeof(uint64_t));
        jobs[v].fixA = calloc(NCODE, sizeof(uint64_t));
        jobs[v].hit = calloc((size_t)NCODE * ND, sizeof(uint64_t));
        if (!jobs[v].total || !jobs[v].fixA || !jobs[v].hit) return 2;
        pthread_create(&threads[v], NULL, work, &jobs[v]);
    }
    for (int v = 0; v < n; v++) pthread_join(threads[v], NULL);
    for (int v = 1; v < n; v++) {
        for (int k = 0; k < NCODE; k++) {
            jobs[0].total[k] += jobs[v].total[k];
            jobs[0].fixA[k] += jobs[v].fixA[k];
        }
        for (size_t k = 0; k < (size_t)NCODE * ND; k++) jobs[0].hit[k] += jobs[v].hit[k];
        for (int h = 0; h <= n; h++)
            for (int p = 0; p <= n; p++) jobs[0].joint[h][p] += jobs[v].joint[h][p];
    }
    printf("n %d\n", n);
    for (int k = 0; k < NCODE; k++) {
        if (!jobs[0].total[k]) continue;
        printf("view %d %llu %llu", k, (unsigned long long)jobs[0].total[k],
               (unsigned long long)jobs[0].fixA[k]);
        for (int d = 0; d < ND; d++)
            printf(" %llu", (unsigned long long)jobs[0].hit[(size_t)k * ND + d]);
        printf("\n");
    }
    for (int h = 0; h <= n; h++)
        for (int p = 0; p <= n; p++)
            if (jobs[0].joint[h][p])
                printf("joint %d %d %llu\n", h, p, (unsigned long long)jobs[0].joint[h][p]);
    return 0;
}
