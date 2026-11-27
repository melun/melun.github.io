"""Exhaustive small-n checks for the written fixed-shift VMPC1 expansion proof."""

from collections import Counter
from itertools import permutations
from math import comb, factorial


def compose(left, right):
    return tuple(left[x] for x in right)


def inverse(p):
    result = [0] * len(p)
    for x, y in enumerate(p):
        result[y] = x
    return tuple(result)


def is_full_cycle(p):
    x = 0
    for step in range(1, len(p) + 1):
        x = p[x]
        if x == 0:
            return step == len(p)


def witness_profile(p, r, masks):
    """Count all (W,X) by (|W|,|X|), counting coincident chains by label."""
    support = [(1 << x) | (1 << p[x]) | (1 << r[x]) for x in range(len(p))]
    counts = Counter()
    for mask, size in masks:
        inside = sum((edge & mask) == edge for edge in support)
        for k in range(1, inside + 1):
            counts[size, k] += comb(inside, k)
    return counts


def minimum_seeds(p, r, masks):
    """Enumerate seed sets; test each by closure with multiplicity of slots."""
    full = (1 << len(p)) - 1
    edges = [(1 << x, 1 << p[x], 1 << r[x]) for x in range(len(p))]
    for mask, size in sorted(masks, key=lambda item: item[1]):
        known = mask
        while True:
            old = known
            for edge in edges:
                if sum(bool(known & slot) for slot in edge) >= 2:
                    known |= edge[0] | edge[1] | edge[2]
            if known == full:
                return size
            if known == old:
                break
    raise AssertionError("the full seed set must generate")


def check(n):
    group = list(permutations(range(n)))
    shift = tuple((x + 1) % n for x in range(n))
    masks = [(mask, bin(mask).count("1")) for mask in range(1 << n)]
    fixed_events = Counter()
    cycle_events = Counter()
    witness_totals = Counter()
    total_conditioned = 0
    for p in group:
        square = compose(p, p)
        fixed_third = compose(shift, square)
        fixed = witness_profile(p, fixed_third, masks)
        fixed_events.update(fixed.keys())
        d = minimum_seeds(p, fixed_third, masks)
        for w in range(d + 1, n + 1):
            assert fixed[w, w - d] >= 1

        undo_square = inverse(square)
        for r in group:
            profile = witness_profile(p, r, masks)
            witness_totals.update(profile)
            u = compose(r, undo_square)
            assert compose(u, square) == r
            if is_full_cycle(u):
                total_conditioned += 1
                cycle_events.update(profile.keys())

    cycles = factorial(n - 1)
    assert total_conditioned == len(group) * cycles
    for w in range(1, n + 1):
        for k in range(1, w + 1):
            assert cycle_events[w, k] == cycles * fixed_events[w, k]
            assert witness_totals[w, k] * comb(n, k) ** 2 == (
                len(group) ** 2 * comb(n, w) * comb(w, k) ** 3
            )
    print(f"n={n}: {len(group)} fixed-shift inputs, {len(group)**2} independent pairs passed")


if __name__ == "__main__":
    for n in range(2, 6):
        check(n)
