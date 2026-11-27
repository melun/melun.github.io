"""Exact numerical certificates for the VMPC1 dense-chain bound.

Take w = ceil(27n/50), k = n-w. A determining set with size at most
floor(2n/25) forces at least w-floor(2n/25) >= k chains inside w vertices.
For any such integer witness threshold j, the written change-of-ensemble
argument bounds the VMPC failure probability by the smaller of one and

    n * C(n,w) * C(w,j)^3 / C(n,j)^2.

For j=k the standard binomial entropy bounds give an upper bound of
n(n+1)^2 exp(n F(w/n)), with natural logarithms and
F(t) = 4t log t - 2(1-t) log(1-t) - 3(2t-1) log(2t-1).
On [27/50,1), F'(t) = 4 log t + 2 log(1-t) - 6 log(2t-1)
is at most 6 log(25/2). Thus rounding w upward costs at most (25/2)^6.
The limiting entropy check below implies the explicit upper bound
n(n+1)^2 (25/2)^6 (3/5)^(n/50) for n >= 3. In particular F(27/50)
is below -1/100: log(5/3) > 2((5/3)-1)/((5/3)+1) = 1/2.
The logarithm inequality follows by integrating the derivative of
log x - 2(x-1)/(x+1), which is positive for x>1.

No floating point or sampling is used. These certificates assess the
numerical inequalities; they rely on the separately stated counting
and average-preimage arguments.
"""

from fractions import Fraction
from math import comb


def moment_bound(n, w, j):
    """First moment including the n-cycle conditioning factor."""
    if not 0 <= j <= w <= n:
        raise ValueError("expected 0 <= j <= w <= n")
    return Fraction(n * comb(n, w) * comb(w, j) ** 3, comb(n, j) ** 2)


def main():
    # Raising exp(F(27/50)) to its 50th power clears all fractional powers.
    ratio = Fraction(27**108, 23**46 * 4**12 * 50**50)
    assert ratio < Fraction(3, 5)
    print("Certified exp(50 F(27/50)) < 3/5, hence F(27/50) < -1/100.")

    # The same symmetric construction works much closer to the estimated
    # optimum. With w=ceil(1731n/3200), 2w-n >= (131/1600)n.
    tighter_ratio = Fraction(
        1731 ** (4 * 1731),
        1469 ** (2 * 1469) * 262 ** (3 * 262) * 3200**3200,
    )
    assert 2 * Fraction(1731, 3200) - 1 == Fraction(131, 1600)
    assert tighter_ratio < Fraction(99, 100)
    # -log(1-u) > u for 0<u<1, so F < -1/(100*3200).
    print("Certified exp(3200 F(1731/3200)) < 99/100, hence F < -1/320000.")

    n = 256
    w = (27 * n + 49) // 50
    d = (2 * n) // 25
    j = w - d  # Use every chain guaranteed by the integer seed cutoff.
    assert (w, j, d) == (139, 119, 20)
    assert moment_bound(n, w, j) < Fraction(11, 500)
    print("n=256: Pr[d(P) <= 20] < 11/500.")

    n = 160_000
    w = (27 * n + 49) // 50
    j = n - w
    planted_bound = moment_bound(n, w, j)
    assert (w, j) == (86_400, 73_600)
    assert planted_bound < Fraction(1, 2**2393)
    # p(n) <= exp(3 sqrt(n)) < 3^(3 sqrt(n)); sqrt(160000)=400.
    output_bound_squared = n * 3**1200 * planted_bound
    assert output_bound_squared < Fraction(1, 2**474)
    print("n=160000: Pr[d(P) <= 12800] < 2^-2393.")
    print("n=160000: Pr[some preimage has d <= 12800] < 2^-237.")


if __name__ == "__main__":
    main()
