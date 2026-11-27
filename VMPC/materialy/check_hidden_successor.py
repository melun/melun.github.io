"""Exact counts at label zero for VMPC1 and its hidden conjugate cycle."""
from itertools import permutations
from math import factorial
from fractions import Fraction


def census(n):
    one = two = long_cycle = long_cycle_hits = 0
    for p in permutations(range(n)):
        q = tuple(p[(p[a] + 1) % n] for a in p)
        z = p.index(0)
        first = q[0] == p[(z + 1) % n]
        second = first and q[q[0]] == p[(z + 2) % n]
        assert first == (p[p[p[0]]] == 0)
        one += first
        two += second

        length, x = 1, q[0]
        while x:
            length += 1
            x = q[x]
        if length == n:
            long_cycle += 1
            long_cycle_hits += first

    total = factorial(n)
    assert one * n == 2 * total
    if n >= 6:
        assert two * n * (n - 1) == 6 * total
    return total, one, two, long_cycle, long_cycle_hits


if __name__ == "__main__":
    print("n total one_hit two_hits n_cycle_outputs_by_input one_hit_on_n_cycle conditional_rate")
    for n in range(3, 11):
        total, one, two, cycles, hits = census(n)
        print(n, total, one, two, cycles, hits, Fraction(hits, cycles), flush=True)
