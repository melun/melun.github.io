"""Exact class-product and fixed-shift multiplicity checks for VMPC1.

For uniform input P, the mean size of the fiber containing P is the sum
of squared fiber sizes divided by n!. We compare two independent ways
of computing its average over uniform shifts T: build the fibers of
P -> P T P^2, or multiply elements within each conjugacy class.
"""

from collections import Counter, defaultdict
from fractions import Fraction
from itertools import permutations
from math import factorial


def cycle_type(p):
    seen = set()
    lengths = []
    for start in range(len(p)):
        if start in seen:
            continue
        point, length = start, 0
        while point not in seen:
            seen.add(point)
            point = p[point]
            length += 1
        lengths.append(length)
    return tuple(sorted(lengths))


def fiber_mean(shift, group):
    fibers = Counter(tuple(p[shift[p[p[x]]]] for x in range(len(p))) for p in group)
    return Fraction(sum(size**2 for size in fibers.values()), len(group))


def class_returns(classes):
    """Pr[A B belongs to C] at each class C, fixing A by conjugation."""
    result = {}
    for kind, members in classes.items():
        a = members[0]
        hits = sum(cycle_type(tuple(a[x] for x in b)) == kind for b in members)
        result[kind] = Fraction(hits, len(members))
    return result


def partition_tables(n):
    """Count partitions with even or odd sign (-1)^(n - number of parts)."""
    even = [1] + [0] * n
    odd = [0] * (n + 1)
    for part in range(1, n + 1):
        for size in range(part, n + 1):
            if part % 2:
                even[size] += even[size - part]
                odd[size] += odd[size - part]
            else:
                even[size] += odd[size - part]
                odd[size] += even[size - part]
    return even, odd


def fixed_point_cap(n, fixed):
    if fixed == 0 or n == 1:
        return Fraction(1)
    expected = Fraction(fixed**2, n) + Fraction((n-fixed)**2, n*(n-1))
    return min(Fraction(1), expected / fixed)


def uniform_fixed_point_cap(n, even):
    # Deleting all fixed points leaves a partition without parts of size 1.
    result = Fraction(0)
    for fixed in range(n + 1):
        left = n - fixed
        count = even[left] - (even[left - 1] if left else 0)
        result += count * fixed_point_cap(n, fixed)
    return result


def distinct_odd_partitions(n):
    counts = [1] + [0] * n
    for part in range(1, n + 1, 2):
        for size in range(n, part - 1, -1):
            counts[size] += counts[size - part]
    return counts[n]


def check_size(n):
    group = list(permutations(range(n)))
    classes = defaultdict(list)
    for p in group:
        classes[cycle_type(p)].append(p)

    returns = class_returns(classes)
    even_counts, odd_counts = partition_tables(n)
    even, odd = even_counts[n], odd_counts[n]
    assert (even, odd) == (
        sum((n - len(kind)) % 2 == 0 for kind in classes),
        sum((n - len(kind)) % 2 == 1 for kind in classes),
    )
    assert even - odd == distinct_odd_partitions(n)
    assert all(mass == 0 for kind, mass in returns.items() if (n - len(kind)) % 2)
    assert all(mass <= fixed_point_cap(n, kind.count(1)) for kind, mass in returns.items())
    all_shifts = sum(returns.values())
    assert all_shifts <= uniform_fixed_point_cap(n, even_counts) <= even

    # Conjugate shifts have the same fiber histogram. Build the fibers
    # at a representative of each shift class, and weight by class size.
    direct_mean = sum(
        len(members) * fiber_mean(members[0], group) for members in classes.values()
    ) / factorial(n)
    assert all_shifts == direct_mean
    if n <= 5:
        assert direct_mean == sum(fiber_mean(t, group) for t in group) / len(group)

    shift = tuple((x + 1) % n for x in range(n))
    fixed_shift = fiber_mean(shift, group)
    transfer_bound = 1 + n * (all_shifts - 1)
    assert fixed_shift <= transfer_bound <= 1 + n * (even - 1)
    print(f"{n:>2} {str(all_shifts):>18} {str(fixed_shift):>14} "
          f"{str(transfer_bound):>16} {1+n*(even-1):>12}")


def main():
    print(" n       uniform shift    fixed cycle     transfer cap   parity cap")
    for n in range(1, 8):
        check_size(n)
    n = 256
    even_counts, odd_counts = partition_tables(n)
    even, odd = even_counts[n], odd_counts[n]
    difference = distinct_odd_partitions(n)
    assert even - odd == difference
    print(f"n={n}: partitions={even+odd}; even classes={even}; "
          f"odd classes={odd}; distinct odd partitions={difference}")
    print(f"n={n}: parity cap={1+n*(even-1)}; previous n*p(n)={n*(even+odd)}")
    fixed_cap = 1 + n * (uniform_fixed_point_cap(n, even_counts) - 1)
    ceiling = -(-fixed_cap.numerator // fixed_cap.denominator)
    print(f"n={n}: fixed-point cap rounded upward={ceiling}")


if __name__ == "__main__":
    main()
