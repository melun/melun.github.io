"""Exact checks for the examples in VMPC-phi-audit.txt. Run using Python 3."""

from collections import Counter, defaultdict
from fractions import Fraction
from itertools import permutations


def check_stage_product():
    for n in range(2, 101):
        product = Fraction(1)
        for remaining in range(n, 1, -1):
            factor = Fraction(remaining - 1, remaining)
            assert 0 < factor < 1
            product *= factor
        assert product == Fraction(1, n)


def vmpc(p):
    n = len(p)
    return tuple(p[(p[p[x]] + 1) % n] for x in range(n))


def check_fiber(fiber, original_size, half_steps=0):
    """Visit every next coordinate that splits the current cell, and every answer."""
    assert (1 << half_steps) * len(fiber) <= original_size
    if len(fiber) == 1:
        return
    for x in range(len(fiber[0])):
        parts = defaultdict(list)
        for p in fiber:
            parts[p[x]].append(p)
        if len(parts) > 1:
            for cell in parts.values():
                halves = 2 * len(cell) <= len(fiber)
                check_fiber(cell, original_size, half_steps + int(halves))


def main():
    check_stage_product()
    print("Exact telescoping products checked for sizes 2 through 100.")
    fibers = defaultdict(list)
    for p in permutations(range(6)):
        fibers[vmpc(p)].append(p)
    assert Counter(map(len, fibers.values())) == {1: 276, 2: 120, 3: 52, 4: 12}
    for fiber in fibers.values():
        check_fiber(fiber, len(fiber))
    example = fibers[(0, 2, 5, 3, 1, 4)]
    assert Counter(p[0] for p in example) == {4: 1, 5: 2}
    after_five = [p for p in example if p[0] == 5]
    assert Counter(p[1] for p in after_five) == {2: 1, 3: 1}
    print("All 460 reachable outputs at n=6 passed for every informative entry choice.")
    # p(160000) <= exp(3*400) < 3^1200, using the written partition bound.
    assert 160_000 * 3**1200 < 2**1920
    assert 2048 - 1920 == 128
    print("At n=160000 the bound for 2048 half-probability answers is below 2^-128.")


if __name__ == "__main__":
    main()
