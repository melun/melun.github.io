"""Enumerate VMPC1 fiber sizes under the fixed cyclic shift."""
from collections import Counter
from itertools import permutations
from math import factorial
from fractions import Fraction


def histogram(n):
    counts = Counter()
    for p in permutations(range(n)):
        output = bytes(p[(p[x] + 1) % n] for x in p)
        counts[output] += 1
    return Counter(counts.values())


if __name__ == "__main__":
    for n in range(2, 11):
        hist = histogram(n)
        total = factorial(n)
        assert sum(size * freq for size, freq in hist.items()) == total
        large = sum(size * freq for size, freq in hist.items() if size > n)
        mean = Fraction(sum(size**2 * freq for size, freq in hist.items()), total)
        print(f"n={n} inputs={total} outputs={sum(hist.values())} max={max(hist)} "
              f"mean={mean} inputs_with_more_than_n_preimages={large}")
        print("  preimages per output -> number of outputs:", sorted(hist.items()))
