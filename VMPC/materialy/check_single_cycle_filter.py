"""Exact coverage and accuracy of the single-cycle filter for VMPC1.

Model: P uniform on the n! permutations of range(n),
S(x) = x+1 mod n, composition right to left, Q = P S P^2, T = P S P^-1,
so that Q = T P^3.  At the label x = 0:
    H : Q(0) = T(0)                  (equivalently P^3(0) = 0)
    C : Q is a single n-cycle
    L : length of the cycle of Q through 0 (C is the event L = n).

Claims checked here; the written derivation is VMPC-single-cycle-filter.txt.
 (R) #{P : H, L = j} is unchanged when S is replaced by any n-cycle U, and
     (n-1)! times it equals #{(P,T) : T n-cycle, P^3(0) = 0, L(T P^3) = j}.
 (K) For T a uniform n-cycle and pi with cycle lengths l_1..l_r,
       Pr[T pi is an n-cycle] = int_0^1 prod_i ((1-t)^l_i - (-t)^l_i) dt,
       E[#j-cycles of T pi]   = (1 - chi_j(pi)/binom(n-1,j)) / j, 1 <= j < n,
     with chi_j(pi) = [u^j] prod_i (1 - (-u)^l_i) / (1+u) (hook characters).
 (M) D_m(u) := E_P prod_{cycles c of P^3} (1-(-u)^|c|) over P in S_m equals
     [z^m] (1+uz)(1+uz^3)/((1-z)(1-u^2 z^3)) = (1+u)(1+u+...+u^(L-1)),
     L = floor((2m+1)/3), m >= 1.  So E[chi_k(P^3)] = 1 if 3k <= 2m-2, else 0.
 (A) a_n := Pr(C) = (1/n) sum_{0 <= k <= 2(n-1)/3} 1/binom(n-1, k),  a_0 := 1;
     equivalently 1/n + sum_{1<=j<n/3} 1/((n-1) binom(n-2,2j-1))
                      + [3|n]/(n binom(n-1,n/3))   (Beta-integral form).
 (B) Pr(H and C) = (a_{n-1} + a_{n-3}) / n for n >= 3.
 (D) Pr(L = j) = (1 - [3j <= 2n-2]/binom(n-1,j))/n for 1 <= j < n, and
     Pr(H and L = j) for all j, by deleting the fixed points of P^3 at 0.
 (E) For n >= 10: m(n) <= a_n <= m(n) + 4/((n-1)(n-2)(n-3)),
     m(n) = 1/n + 1/((n-1)(n-2)).  Consequences for Pr(H|C)/Pr(H) are
     proved for all n >= N0 by a polynomial shift test, and checked exactly
     below N0.  For 2 <= j <= n-1 and n >= 5,
       n(2n-9)/(2(n-1)(n-2)) <= Pr(H | L=j)/Pr(H) <= n/(n-2).

Everything uses exact integers and fractions.  Run with --deep to extend
the exhaustive character check to n = 10 (about a minute longer).
"""
import sys
from collections import Counter
from fractions import Fraction
from itertools import permutations
from math import comb, factorial


# ---------------------------------------------------------------- polynomials
def padd(a, b):
    out = [0] * max(len(a), len(b))
    for i, c in enumerate(a):
        out[i] += c
    for i, c in enumerate(b):
        out[i] += c
    return out


def pmul(a, b):
    out = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                out[i + j] += x * y
    return out


def peval(p, x):
    total = 0
    for c in reversed(p):
        total = total * x + c
    return total


def pshift(p, s):
    """Coefficients of p(s + k) as a polynomial in k."""
    out = [0] * len(p)
    for i, c in enumerate(p):
        for r in range(i + 1):
            out[r] += c * comb(i, r) * s ** (i - r)
    return out


def nonnegative_from(p, start):
    """Sufficient test that p(n) >= 0 for every real n >= start."""
    return all(c >= 0 for c in pshift(p, start))


def div_one_plus_u(poly):
    """Exact quotient of poly(u) by 1+u; asserts divisibility."""
    quotient, prev = [], 0
    for c in poly[:-1]:
        prev = c - prev
        quotient.append(prev)
    assert poly[-1] == prev, "not divisible by 1+u"
    return quotient


def integral01(poly):
    return sum((Fraction(c, k + 1) for k, c in enumerate(poly)), Fraction(0))


# ------------------------------------------------------------ permutations
def cycle_lengths(perm):
    n, seen, out = len(perm), [False] * len(perm), []
    for s in range(n):
        if not seen[s]:
            length, x = 0, s
            while not seen[x]:
                seen[x] = True
                x = perm[x]
                length += 1
            out.append(length)
    return out


def n_cycles(n):
    """All n-cycles on range(n), as lookup tables."""
    for rest in permutations(range(1, n)):
        order = (0,) + rest
        table = [0] * n
        for i in range(n):
            table[order[i]] = order[(i + 1) % n]
        yield table


def partitions(n, largest=None):
    largest = n if largest is None else largest
    if n == 0:
        yield []
        return
    for first in range(min(n, largest), 0, -1):
        for rest in partitions(n - first, first):
            yield [first] + rest


def z_lambda(parts):
    z = 1
    for length, mult in Counter(parts).items():
        z *= length ** mult * factorial(mult)
    return z


def perm_of_type(parts):
    table, start = [], 0
    for length in parts:
        table.extend(range(start + 1, start + length))
        table.append(start)
        start += length
    return table


def orbit_length_at_zero(step):
    x, length = step(0), 1
    while x != 0:
        x, length = step(x), length + 1
    return length


# ------------------------------------------------------------ the formulas
def f_poly(length):
    """(1-t)^l - (-t)^l; the t^l terms cancel."""
    return [comb(length, k) * (-1) ** k for k in range(length)]


def full_cycle_probability(lengths):
    """(K): Pr[T pi is an n-cycle] for T a uniform n-cycle."""
    prod = [1]
    for length in lengths:
        prod = pmul(prod, f_poly(length))
    return integral01(prod)


def hook_characters(lengths):
    """chi_k(pi), k = 0..n-1, for pi with the given cycle lengths."""
    prod = [1]
    for length in lengths:
        prod = pmul(prod, [1] + [0] * (length - 1) + [-(-1) ** length])
    return div_one_plus_u(prod)


def coverage(n):
    """(A): a_n = Pr(Q is an n-cycle), hook-character form."""
    if n == 0:
        return Fraction(1)
    return sum((Fraction(1, comb(n - 1, k)) for k in range(2 * (n - 1) // 3 + 1)),
               Fraction(0)) / n


def coverage_beta(n):
    """(A), Beta-integral form: int_0^1 of the coefficient of z^n."""
    if n == 0:
        return Fraction(1)
    total = Fraction(1, n)
    for j in range(1, n // 3 + 1):
        if 3 * j < n:
            total += Fraction(1, (n - 1) * comb(n - 2, 2 * j - 1))
        else:
            total += Fraction(1, n * comb(n - 1, j))
    return total


def joint_cycle(n):
    """(B): Pr(H and C)."""
    return (coverage(n - 1) + coverage(n - 3)) / n


def D_poly(m):
    """D_m(u) = E_P prod over cycles c of P^3 of (1 - (-u)^|c|), P in S_m."""
    d = [0] * (m + 1)
    for ez, eu in ((0, 0), (1, 1), (3, 1), (4, 2)):
        if ez <= m:
            for b in range((m - ez) // 3 + 1):
                d[2 * b + eu] += 1
    return d


def hook_mean(m):
    """E[chi_k(P^3)], k = 0..m-1."""
    return div_one_plus_u(D_poly(m))


def hook_mean_two_fixed(m):
    """E[chi_k(id_2 + P^3)] with P uniform on m-2 labels, k = 0..m-1."""
    d = D_poly(m - 2)
    return [(d[k] if k < len(d) else 0) + (d[k - 1] if 1 <= k <= len(d) else 0)
            for k in range(m)]


def length_dist(m):
    """Pr(L = j), j = 1..m."""
    if m == 1:
        return {1: Fraction(1)}
    chi = hook_mean(m)
    out = {j: (1 - Fraction(chi[j], comb(m - 1, j))) / m for j in range(1, m)}
    out[m] = coverage(m)
    return out


def length_dist_two_fixed(m):
    """Cycle length through a uniform label of T (id_2 + P^3), size m."""
    chi = hook_mean_two_fixed(m)
    out = {i: (1 - Fraction(chi[i], comb(m - 1, i))) / m for i in range(1, m)}
    out[m] = coverage(m - 2)
    return out


def joint_length(n):
    """(D): Pr(H and L = j), j = 1..n, for n >= 3."""
    a, b = length_dist(n - 1), length_dist_two_fixed(n - 1)
    out = {1: Fraction(0)}
    for j in range(2, n + 1):
        out[j] = (a[j - 1] + b[j - 1]) / n
    return out


# ------------------------------------------------------------- the checks
def census(n, shift):
    """hist[(L, H)] over all P, with H computed directly as Q(0) == T(0)."""
    hist = Counter()
    for p in permutations(range(n)):
        def step(x):
            return p[shift[p[p[x]]]]
        length = orbit_length_at_zero(step)
        hit = step(0) == p[shift[p.index(0)]]
        hist[length, hit] += 1
    return hist


def check_reduction(nmax):
    for n in range(3, nmax + 1):
        shift = [(x + 1) % n for x in range(n)]
        base = census(n, shift)
        for u in n_cycles(n):
            assert census(n, u) == base, (n, u)
        model = Counter()
        for p in permutations(range(n)):
            cube = [p[p[p[x]]] for x in range(n)]
            hit = cube[0] == 0
            for t in n_cycles(n):
                model[orbit_length_at_zero(lambda x: t[cube[x]]), hit] += 1
        assert model == Counter({k: v * factorial(n - 1) for k, v in base.items()})
    print(f"(R) reduction: identical (L,H) histograms for every n-cycle shift and "
          f"for independent (P,T), n = 3..{nmax}")


def check_character_formula(nmax):
    for n in range(2, nmax + 1):
        cycles = list(n_cycles(n))
        cycle_count = factorial(n - 1)
        assert len(cycles) == cycle_count
        for parts in partitions(n):
            pi = perm_of_type(parts)
            counts = [0] * (n + 1)
            for t in cycles:
                for length in cycle_lengths([t[pi[x]] for x in range(n)]):
                    counts[length] += 1
            assert counts[n] == cycle_count * full_cycle_probability(parts)
            chi = hook_characters(parts)
            for j in range(1, n):
                assert Fraction(counts[j], cycle_count) == \
                    (1 - Fraction(chi[j], comb(n - 1, j))) / j
    print(f"(K) integral formula and hook-character cycle counts: every cycle type, "
          f"n = 2..{nmax}")


def check_closed_forms(nmax):
    for n in range(1, nmax + 1):
        a = coverage(n)
        # sum over cycle types of P, each P-cycle of length l contributing
        # f_l if 3 does not divide l and f_{l/3}^3 if it does
        by_type = Fraction(0)
        expected_D = [Fraction(0)] * (n + 1)
        for parts in partitions(n):
            prod_t, prod_u = [1], [1]
            for length in parts:
                if length % 3:
                    pieces = [length]
                else:
                    pieces = [length // 3] * 3
                for piece in pieces:
                    prod_t = pmul(prod_t, f_poly(piece))
                    prod_u = pmul(prod_u, [1] + [0] * (piece - 1) + [-(-1) ** piece])
            by_type += integral01(prod_t) / z_lambda(parts)
            for k, c in enumerate(prod_u):
                expected_D[k] += Fraction(c, z_lambda(parts))
        assert a == by_type == coverage_beta(n), n
        assert expected_D == D_poly(n), n
        chi = hook_mean(n)
        assert a == sum(Fraction(chi[k], comb(n - 1, k)) for k in range(n)) / n
        dist = length_dist(n)
        assert sum(dist.values()) == 1
        if n >= 3:
            joint = joint_length(n)
            assert joint[n] == joint_cycle(n)
            assert sum(joint.values()) == Fraction(2, n)
            assert all(0 <= joint[j] <= dist[j] for j in dist)
        if n >= 2:
            two = length_dist_two_fixed(n)
            assert sum(two.values()) == 1
    for m in range(1, 401):
        top = (2 * m + 1) // 3
        assert D_poly(m) == pmul([1, 1], [1] * top) + [0] * (m - top), m
        assert hook_mean(m) == [1] * top + [0] * (m - top), m
    for n in range(1, 201):
        assert coverage(n) == coverage_beta(n), n
    print(f"(M),(A),(B),(D) closed forms agree with the cycle-type sums, n = 1..{nmax}; "
          f"(M) for m <= 400 and both forms of (A) for n <= 200")


# Exhaustive counts at n = 11..14 from census_single_cycle.c:
# for each L = 1..n the pair (#P with L, #P with L and H).
C_CENSUS = {
    11: [(3265920, 0), (3548160, 564480), (3598560, 675360), (3611520, 704160), (3614400, 711360), (3611520, 714240), (3628800, 717120), (3628800, 725760), (3628800, 725760), (3628800, 725760), (4151520, 993600)],
    12: [(36288000, 0), (39191040, 5806080), (39674880, 6854400), (39795840, 7106400), (39830400, 7171200), (39830400, 7185600), (39795840, 7188480), (39916800, 7227360), (39916800, 7257600), (39916800, 7257600), (39916800, 7257600), (44928000, 9521280)],
    13: [(439084800, 0), (471744000, 65318400), (476824320, 76204800), (478033920, 78624000), (478396800, 79228800), (478483200, 79401600), (478396800, 79401600), (478033920, 79349760), (479001600, 79591680), (479001600, 79833600), (479001600, 79833600), (479001600, 79833600), (532016640, 101381760)],
    14: [(5748019200, 0), (6147187200, 798336000), (6205248000, 921715200), (6218311680, 947116800), (6222182400, 953164800), (6223392000, 954979200), (6223392000, 955411200), (6222182400, 955584000), (6227020800, 956067840), (6227020800, 958003200), (6227020800, 958003200), (6227020800, 958003200), (6227020800, 958003200), (6833272320, 1179653760)],
}


def check_census(nmax):
    print("n  total  C  H&C  Pr(H|C)  [exhaustive, fixed shift S]")
    for n in range(3, nmax + 1):
        hist = census(n, [(x + 1) % n for x in range(n)])
        total = factorial(n)
        dist, joint = length_dist(n), joint_length(n)
        for j in range(1, n + 1):
            assert hist[j, False] + hist[j, True] == total * dist[j], (n, j)
            assert hist[j, True] == total * joint[j], (n, j)
        assert hist[n, False] + hist[n, True] == total * coverage(n)
        assert hist[n, True] == total * joint_cycle(n)
        both = hist[n, True]
        cyc = both + hist[n, False]
        print(n, total, cyc, both, Fraction(both, cyc), flush=True)
    for n, rows in C_CENSUS.items():
        if rows is None:
            continue
        total = factorial(n)
        dist, joint = length_dist(n), joint_length(n)
        assert sum(r[0] for r in rows) == total
        for j, (all_j, hit_j) in enumerate(rows, start=1):
            assert all_j == total * dist[j] and hit_j == total * joint[j], (n, j)
        print(n, total, rows[-1][0], rows[-1][1], Fraction(rows[-1][1], rows[-1][0]),
              "[census_single_cycle.c]")
    print("(A),(B),(D) match the exhaustive census for every cycle length L")


# --------------------------------------------------------------- the bounds
def recip(num, roots, scale=1):
    """num(n) / (scale * prod (n - r)) as a (numerator, denominator) pair."""
    den = [scale]
    for r in roots:
        den = pmul(den, [-r, 1])
    return (num, den)


def rf_add(*terms):
    num, den = [0], [1]
    for a, b in terms:
        num, den = padd(pmul(num, b), pmul(a, den)), pmul(den, b)
    return num, den


def rf_div(x, y):
    return pmul(x[0], y[1]), pmul(x[1], y[0])


def rf_leq(x, y, start):
    """Proves x(n) <= y(n) for all n >= start (denominators positive there)."""
    assert nonnegative_from(x[1], start) and peval(x[1], start) > 0
    assert nonnegative_from(y[1], start) and peval(y[1], start) > 0
    gap = padd(pmul(y[0], x[1]), [-c for c in pmul(x[0], y[1])])
    return nonnegative_from(gap, start)


def main_term(k):  # m(n-k)
    return rf_add(recip([1], [k]), recip([1], [k + 1, k + 2]))


def error_term(k):  # e(n-k) = 4/((n-k-1)(n-k-2)(n-k-3))
    return recip([4], [k + 1, k + 2, k + 3])


def rf_value(x, n):
    return Fraction(peval(x[0], n), peval(x[1], n))


def check_bounds(nmax, start, K):
    """(E).  a_n >= m(n) needs n >= 4; a_n <= m(n) + e(n) needs n >= 10, so the
    rational bounds below bracket the ratio for n >= 13."""
    assert start >= 13
    m = lambda n: Fraction(1, n) + Fraction(1, (n - 1) * (n - 2))
    e = lambda n: Fraction(4, (n - 1) * (n - 2) * (n - 3))
    for n in range(10, nmax + 1):
        assert m(n) <= coverage(n) <= m(n) + e(n), n
    upper = rf_div(rf_add(main_term(1), error_term(1), main_term(3), error_term(3)),
                   rf_add(main_term(0), main_term(0)))
    lower = rf_div(rf_add(main_term(1), main_term(3)),
                   rf_add(main_term(0), main_term(0), error_term(0), error_term(0)))
    for n in range(13, nmax + 1):       # the rational functions mean what they say
        r = joint_cycle(n) * n / (2 * coverage(n))
        assert rf_value(upper, n) == (m(n - 1) + e(n - 1) + m(n - 3) + e(n - 3)) / (2 * m(n))
        assert rf_value(lower, n) == (m(n - 1) + m(n - 3)) / (2 * (m(n) + e(n)))
        assert rf_value(lower, n) <= r <= rf_value(upper, n), n
    target_low = rf_add(([1], [1]), recip([2], [0]))           # 1 + 2/n
    target_up = rf_add(target_low, recip([K], [0, 0]))          # 1 + 2/n + K/n^2
    assert rf_leq(target_low, lower, start) and rf_leq(upper, target_up, start)
    for n in range(6, start):
        r = joint_cycle(n) * n / (2 * coverage(n))
        assert 1 + Fraction(2, n) <= r <= 1 + Fraction(2, n) + Fraction(K, n * n), n
    print(f"(E) m(n) <= a_n <= m(n)+e(n) exactly for 10 <= n <= {nmax}; "
          f"1+2/n <= Pr(H|C)/Pr(H) <= 1+2/n+{K}/n^2 for all n >= 6 "
          f"(shift test from n = {start}, exact below)")


def check_length_bounds(nmax, coeff_max):
    """(E) for the length feature.  With kappa = E chi/binom >= 0,
    ratio_j = n/(n-1) * (1 - (kappa_{n-1}(j-1) + kappa'_{n-1}(j-1))/2) / (1 - kappa_n(j)),
    0 <= kappa_n(j) <= 1/(n-1), 0 <= kappa + kappa' <= 5/(n-2) for 2 <= j <= n-1."""
    for m in range(1, coeff_max + 1):
        assert set(hook_mean(m)) <= {0, 1}
        if m >= 2:
            assert hook_mean(m)[m - 1] == 0          # E[sign P] = 0
            two = hook_mean_two_fixed(m)
            assert min(two) >= 0 and max(two) <= 4
        if m >= 4:
            assert hook_mean_two_fixed(m)[m - 1] == 0
    worst_high = worst_low = 0
    for n in range(5, nmax + 1):
        dist, joint = length_dist(n), joint_length(n)
        low = Fraction(n * (2 * n - 9), 2 * (n - 1) * (n - 2))
        high = Fraction(n, n - 2)
        for j in range(2, n):
            r = joint[j] * n / (2 * dist[j])
            assert low <= r <= high, (n, j)
            if n >= 6:
                worst_high = max(worst_high, (r - 1) * n)
                worst_low = max(worst_low, (1 - r) * n)
    print(f"(E) E chi_k(P^3) in {{0,1}} and two-fixed-point means in [0,4] for m <= {coeff_max}; "
          f"n(2n-9)/(2(n-1)(n-2)) <= Pr(H|L=j)/Pr(H) <= n/(n-2) for 5 <= n <= {nmax}, "
          f"2 <= j <= n-1")
    print(f"    observed for 6 <= n <= {nmax}: max n*(ratio-1) = {float(worst_high):.4f}, "
          f"max n*(1-ratio) = {float(worst_low):.4f}")


def report(sizes):
    print("n  Pr(C)*n  Pr(H&C)*n^2  Pr(H|C)*n/2  n^2*(Pr(H|C)-2/n)  max_j<n |ratio_j-1|*n")
    for n in sizes:
        a, b = coverage(n), joint_cycle(n)
        cond = b / a
        line = (f"{n:6d} {float(a * n):.6f} {float(b * n * n):.6f} "
                f"{float(cond * n / 2):.6f} {float(n * n * (cond - Fraction(2, n))):.4f}")
        if n <= 400:
            dist, joint = length_dist(n), joint_length(n)
            dev = max(abs(joint[j] * n / (2 * dist[j]) - 1) for j in range(2, n))
            line += f" {float(dev * n):.4f}"
        print(line, flush=True)


if __name__ == "__main__":
    deep = "--deep" in sys.argv
    check_closed_forms(18)
    check_character_formula(10 if deep else 9)
    check_reduction(7)
    check_census(10)
    check_bounds(300, 40, 20)
    check_length_bounds(150, 400)
    report([6, 7, 8, 9, 10, 11, 12, 13, 20, 50, 100, 200, 400, 1000, 3000])
