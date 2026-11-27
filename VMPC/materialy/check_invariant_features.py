"""All relabeling-invariant features of (Q, 0) versus the edge hit H.

Same model as check_single_cycle_filter.py: P uniform on S_n, S(x)=x+1 mod n,
Q = P S P^2, T = P S P^-1, H : Q(0) = T(0).  The feature is
    F = (cycle type of Q, length L of the Q-cycle through 0).
Every statistic of (Q, 0) that is unchanged by relabeling P, S and 0
together is a function of F.

Claims (derivation in VMPC-single-cycle-filter.txt, section 6):
 (T) Pr(type Q = mu) = (1/z_mu) sum_{0 <= k <= 2(n-1)/3} (-1)^k chi_k(mu)/binom(n-1,k),
     chi_k the hook character of shape (n-k, 1^k);  Pr(F = (mu,j)) is this
     times j m_j(mu)/n.
 (J) Given H, F is obtained from the type of Q' = T' pi' on n-1 labels by
     lengthening the cycle through a uniform label by one, where pi' is
     P'^3 or id_2 + P''^3 with probability 1/2 each.
 (V) TV(law(F | H), law(F)) <= d_1 + d_0 + 1/n, where 2 d_0 = n a_n - 1 and
     2 d_1 is the average over the two cases of sum_{k>=1} E chi_k(pi')/binom(n-2,k).
     Hence TV = O(1/n); the exact TV is printed for n <= 22.
Exact arithmetic throughout; the census check is exhaustive for n <= 9.
"""
from collections import Counter
from fractions import Fraction
from itertools import permutations
from math import comb, factorial

from check_single_cycle_filter import (
    coverage, cycle_lengths, hook_characters, hook_mean, hook_mean_two_fixed,
    partitions, z_lambda)


def key(parts):
    return tuple(sorted(parts, reverse=True))


def type_law(n, hook_means):
    """Law of the cycle type of T pi when E chi_k(pi) = hook_means[k]."""
    law = {}
    for parts in partitions(n):
        chi = hook_characters(parts)
        s = sum(Fraction((-1) ** k * chi[k] * hook_means[k], comb(n - 1, k))
                for k in range(n) if hook_means[k])
        law[key(parts)] = s / z_lambda(parts)
    return law


def feature_law(n):
    """(T): Pr(F = (mu, j))."""
    out = {}
    for mu, p in type_law(n, hook_mean(n)).items():
        mult = Counter(mu)
        for j in mult:
            out[mu, j] = p * j * mult[j] / n
    return out


def feature_law_given_hit(n):
    """(J): Pr(F = (mu, j) | H), n >= 4."""
    m = n - 1
    laws = [type_law(m, hook_mean(m)), type_law(m, hook_mean_two_fixed(m))]
    out = Counter()
    for law in laws:
        for mu, p in law.items():
            mult = Counter(mu)
            for i in mult:
                longer = list(mu)
                longer.remove(i)
                longer.append(i + 1)
                out[key(longer), i + 1] += p * i * mult[i] / m / 2
    return dict(out)


def census_features(n):
    shift = [(x + 1) % n for x in range(n)]
    all_f, hit_f = Counter(), Counter()
    for p in permutations(range(n)):
        q = [p[shift[p[p[x]]]] for x in range(n)]
        length, x = 1, q[0]
        while x:
            length, x = length + 1, q[x]
        f = (key(cycle_lengths(q)), length)
        all_f[f] += 1
        if q[0] == p[shift[p.index(0)]]:
            hit_f[f] += 1
    return all_f, hit_f


def tv(a, b):
    keys = set(a) | set(b)
    return sum(abs(a.get(k, 0) - b.get(k, 0)) for k in keys) / 2


def tv_bound(n):
    d0 = (n * coverage(n) - 1) / 2
    m = n - 1
    s1 = sum(Fraction(c, comb(m - 1, k)) for k, c in enumerate(hook_mean(m)) if k >= 1)
    s3 = sum(Fraction(c, comb(m - 1, k)) for k, c in enumerate(hook_mean_two_fixed(m)) if k >= 1)
    d1 = (s1 + s3) / 4
    return d1 + d0 + Fraction(1, n)


if __name__ == "__main__":
    for n in range(4, 10):
        all_f, hit_f = census_features(n)
        total, hits = factorial(n), 2 * factorial(n) // n
        law, law_h = feature_law(n), feature_law_given_hit(n)
        assert {f: Fraction(c, total) for f, c in all_f.items()} == \
            {f: p for f, p in law.items() if p}, n
        assert {f: Fraction(c, hits) for f, c in hit_f.items()} == \
            {f: p for f, p in law_h.items() if p}, n
        assert sum(hit_f.values()) == hits
    print("(T),(J) match the exhaustive census of (cycle type of Q, L) and H for n = 4..9")
    print("n  exact TV(F|H, F)  n*TV  bound(V)  n*bound  max over F of Pr(H|F)/Pr(H)")
    for n in list(range(4, 23)):
        law, law_h = feature_law(n), feature_law_given_hit(n)
        assert sum(law.values()) == 1 and sum(law_h.values()) == 1
        d, bound = tv(law_h, law), tv_bound(n)
        assert d <= bound, n
        worst = max(law_h.get(f, 0) / p for f, p in law.items() if p)
        print(f"{n:3d} {float(d):.6f} {float(n * d):.4f} {float(bound):.6f} "
              f"{float(n * bound):.4f} {float(worst):.4f}", flush=True)
    for n in (50, 100, 400, 1000):
        print(f"{n:5d}  bound(V) = {float(tv_bound(n)):.6f}, n*bound = {float(n * tv_bound(n)):.4f}")
    print("(V) TV(law(F|H), law(F)) <= bound(V) = O(1/n) at every size checked")
    # Rare feature values keep constant likelihood ratios, so only coverage-
    # weighted statements such as (V) can hold for the full feature F.
    print("rare values: Q a transposition through 0, F = ((2,1,...,1), 2)")
    for n in (14, 15, 16, 17, 20, 23, 26, 29):
        law, law_h = feature_law(n), feature_law_given_hit(n)
        f = ((2,) + (1,) * (n - 2), 2)
        ratio = law_h.get(f, 0) / law[f]
        expected = {2: Fraction(3 * n, 2 * n + 2), 0: Fraction(3, 4), 1: Fraction(0)}[n % 3]
        assert ratio == expected, n
        print(f"  n={n:2d}  Pr(H|F)/Pr(H) = {ratio}   Pr(F) = {float(law[f]):.2e}")
