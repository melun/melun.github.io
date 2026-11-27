/* Exact counts of local VMPC1 features by partial enumeration.
 *
 * P is a permutation of 0..n-1, S(x) = x+1 mod n and Q(x) = P[(P[P[x]]+1) mod n]
 * (Q = P S P^2, right to left).  A feature is a list of conditions
 * Q(y) = t at labels y near 0, optionally with an event at 0:
 *   all : no extra event
 *   A   : P(0) = 0
 *   H   : P^3(0) = 0, the edge hit at 0 (VMPCSuccessor.lean, hit_iff)
 * Only the values of P that the conditions query are enumerated.  A leaf
 * that has fixed P at m labels stands for (n-m)! permutations, so the
 * program prints, for each m, the number of leaves with m fixed labels;
 * the exact count is sum_m leaves[m] * (n-m)!.
 *
 * Features (labels mod n):
 *   R1 : Q(-1) = 0                      (H0 = Q S^-1 fixes 0)
 *   R2 : Q(-1) = 0, Q(-2) = -1
 *   R3 : Q(-1) = 0, Q(-2) = -1, Q(-3) = -2
 *   F1 : Q(-1) = 0, Q(0) = -2
 *   F2 : Q(-1) = 0, Q(1) = -1
 *
 * Build and run:
 *   cc -O2 -o count_local_features count_local_features.c
 *   ./count_local_features R2 H 20
 * Output: "R2 H 20 m:leaves m:leaves ...".  check_aggregation.py holds the
 * resulting counts for 15 <= n <= 30 (R3 with H up to n = 18).
 */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define MAXN 64
#define NREG 8

enum { LOADC, PQ, SHIFT, FORCE, END };
typedef struct { int op, d, s, c; } Op;

static int n, pv[MAXN], used[MAXN], ndom;
static Op prog[64];
static int nprog;
static uint64_t leaves[MAXN + 1];

static int mod(int a) { return ((a % n) + n) % n; }

static void emit(int op, int d, int s, int c) {
    prog[nprog].op = op;
    prog[nprog].d = d;
    prog[nprog].s = s;
    prog[nprog].c = c;
    nprog++;
}

/* Q(y) = t: r1 = P(y), r2 = P(r1), r3 = r2 + 1, force P(r3) = t */
static void goal(int y, int t) {
    emit(LOADC, 0, 0, y);
    emit(PQ, 1, 0, 0);
    emit(PQ, 2, 1, 0);
    emit(SHIFT, 3, 2, 0);
    emit(FORCE, 0, 3, t);
}

static void run(int pc, int *regs) {
    for (;;) {
        const Op *o = &prog[pc];
        switch (o->op) {
        case LOADC:
            regs[o->d] = mod(o->c);
            pc++;
            break;
        case SHIFT:
            regs[o->d] = (regs[o->s] + 1) % n;
            pc++;
            break;
        case PQ: {
            int x = regs[o->s];
            if (pv[x] >= 0) {
                regs[o->d] = pv[x];
                pc++;
                break;
            }
            int saved[NREG];
            memcpy(saved, regs, sizeof saved);
            for (int v = 0; v < n; v++) {
                if (used[v]) continue;
                pv[x] = v; used[v] = 1; ndom++;
                regs[o->d] = v;
                run(pc + 1, regs);
                memcpy(regs, saved, sizeof saved);
                pv[x] = -1; used[v] = 0; ndom--;
            }
            return;
        }
        case FORCE: {
            int x = regs[o->s], t = mod(o->c);
            if (pv[x] >= 0) {
                if (pv[x] != t) return;
                pc++;
                break;
            }
            if (used[t]) return;
            int saved[NREG];
            memcpy(saved, regs, sizeof saved);
            pv[x] = t; used[t] = 1; ndom++;
            run(pc + 1, regs);
            memcpy(regs, saved, sizeof saved);
            pv[x] = -1; used[t] = 0; ndom--;
            return;
        }
        case END:
            leaves[ndom]++;
            return;
        }
    }
}

int main(int argc, char **argv) {
    if (argc != 4) {
        fprintf(stderr, "usage: %s R1|R2|R3|F1|F2 all|A|H n\n", argv[0]);
        return 1;
    }
    const char *feature = argv[1], *kind = argv[2];
    n = atoi(argv[3]);
    if (n < 5 || n > MAXN) {
        fprintf(stderr, "n must be between 5 and %d\n", MAXN);
        return 1;
    }
    nprog = 0;
    if (!strcmp(kind, "A")) {
        emit(LOADC, 0, 0, 0);
        emit(FORCE, 0, 0, 0);
    } else if (!strcmp(kind, "H")) {
        emit(LOADC, 0, 0, 0);
        emit(PQ, 1, 0, 0);
        emit(PQ, 2, 1, 0);
        emit(FORCE, 0, 2, 0);
    } else if (strcmp(kind, "all")) {
        fprintf(stderr, "kind must be all, A or H\n");
        return 1;
    }
    goal(-1, 0);
    if (!strcmp(feature, "R2") || !strcmp(feature, "R3")) goal(-2, -1);
    if (!strcmp(feature, "R3")) goal(-3, -2);
    if (!strcmp(feature, "F1")) goal(0, -2);
    if (!strcmp(feature, "F2")) goal(1, -1);
    if (strcmp(feature, "R1") && strcmp(feature, "R2") && strcmp(feature, "R3") &&
        strcmp(feature, "F1") && strcmp(feature, "F2")) {
        fprintf(stderr, "unknown feature\n");
        return 1;
    }
    emit(END, 0, 0, 0);
    for (int x = 0; x < n; x++) { pv[x] = -1; used[x] = 0; }
    ndom = 0;
    int regs[NREG] = {0};
    run(0, regs);
    printf("%s %s %d", feature, kind, n);
    for (int m = 0; m <= n; m++)
        if (leaves[m]) printf(" %d:%llu", m, (unsigned long long)leaves[m]);
    printf("\n");
    return 0;
}
