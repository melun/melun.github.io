/* Exhaustive VMPC1 census at label 0 for one size n (default 11).
 *
 * P runs over all n! permutations, S(x) = x+1 mod n, Q = P S P^2 read
 * right to left, so Q(x) = P[(P[P[x]] + 1) mod n], and T = P S P^-1.
 * For each length L = 1..n it prints the number of P whose Q-cycle through
 * 0 has length L, and the number of those with Q(0) = T(0), the event H.
 * H is computed directly from T(0) = P[(P^-1(0) + 1) mod n].
 *
 * Build and run (one thread per value of P[0]):
 *   cc -O2 -o census_single_cycle census_single_cycle.c -lpthread
 *   ./census_single_cycle 11
 * The rows printed for n = 11, 12, 13 are copied into C_CENSUS in
 * check_single_cycle_filter.py, which compares them with the formulas.
 */
#include <pthread.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

#define MAXN 16

static int n;

struct job {
    int first;
    uint64_t all[MAXN + 1];
    uint64_t hit[MAXN + 1];
};

static void *run(void *arg) {
    struct job *job = arg;
    int p[MAXN], c[MAXN], next[MAXN];
    for (int v = 0; v < n; v++) next[v] = (v + 1) % n;
    p[0] = job->first;
    for (int v = 0, i = 1; v < n; v++)
        if (v != job->first) p[i++] = v;
    int m = n - 1, *a = p + 1;
    for (int i = 0; i < m; i++) c[i] = 0;

    for (;;) {
        int x = 0, length = 0;
        do {
            x = p[next[p[p[x]]]];
            length++;
        } while (x != 0);
        int inv0 = 0;
        while (p[inv0] != 0) inv0++;
        int q0 = p[next[p[p[0]]]], t0 = p[next[inv0]];
        job->all[length]++;
        if (q0 == t0) job->hit[length]++;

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
    if (n < 3 || n > MAXN) {
        fprintf(stderr, "n must be between 3 and %d\n", MAXN);
        return 1;
    }
    struct job jobs[MAXN] = {0};
    pthread_t threads[MAXN];
    for (int v = 0; v < n; v++) {
        jobs[v].first = v;
        pthread_create(&threads[v], NULL, run, &jobs[v]);
    }
    uint64_t all[MAXN + 1] = {0}, hit[MAXN + 1] = {0}, total = 0;
    for (int v = 0; v < n; v++) {
        pthread_join(threads[v], NULL);
        for (int l = 1; l <= n; l++) {
            all[l] += jobs[v].all[l];
            hit[l] += jobs[v].hit[l];
        }
    }
    printf("n %d\n", n);
    for (int l = 1; l <= n; l++) {
        printf("L %d all %llu hit %llu\n", l, (unsigned long long)all[l],
               (unsigned long long)hit[l]);
        total += all[l];
    }
    printf("total %llu\n", (unsigned long long)total);
    return 0;
}
