"""Exact single-cycle VMPC1 census and finite certificate (Python standard library)."""

from collections import Counter, defaultdict
from itertools import permutations
from math import factorial, gcd


def compose(left, right):
    return tuple(left[x] for x in right)


def inverse(p):
    result = [0] * len(p)
    for x, y in enumerate(p):
        result[y] = x
    return tuple(result)


def output(p, shift):
    return compose(p, compose(shift, compose(p, p)))


def orbit(p, start=0):
    sequence = [start]
    x = p[start]
    while x != start:
        sequence.append(x)
        x = p[x]
    return tuple(sequence)


def words_through_length_two(s, c):
    letters = (s, inverse(s), c, inverse(c))
    result = {tuple(range(len(s))), *letters}
    result.update(compose(a, b) for a in letters for b in letters)
    return result


def affine_cycles(n):
    return {
        p for a in range(n) if gcd(a, n) == 1 for b in range(n)
        for p in [tuple((a * i + b) % n for i in range(n))]
        if len(orbit(p)) == n
    }


def cube_roots_of_identity(n):
    f = factorial(n)
    return sum(f // (3**j * factorial(j) * factorial(n - 3*j))
               for j in range(n//3 + 1))


def check_size(n):
    s = tuple((i + 1) % n for i in range(n))
    fibers = defaultdict(set)
    cube_counts = Counter()
    for p in permutations(range(n)):
        q = output(p, s)
        if len(orbit(q)) == n:
            fibers[q].add(p)
        if n <= 8:
            cube_counts[compose(p, compose(p, p))] += 1
    if cube_counts:
        assert max(cube_counts.values()) == cube_roots_of_identity(n)

    affine = affine_cycles(n)
    accepted = sum(map(len, fibers.values()))
    affine_mass = 0
    word_mass = 0
    swap_mass = 0
    for q, fiber in fibers.items():
        c = orbit(q)
        ci = inverse(c)
        twin = compose(ci, compose(s, c))
        assert orbit(twin) == ci
        assert {compose(ci, compose(inverse(p), c)) for p in fiber} == fibers[twin]

        actual_affine = set()
        for p in fiber:
            hidden = compose(p, compose(s, inverse(p)))
            if compose(ci, compose(hidden, c)) in affine:
                actual_affine.add(p)

        # Independent check. Every possible conjugator for each proposed
        # hidden cycle is determined by its image of the starting point.
        predicted_affine = set()
        for h in affine:
            for anchor in range(n):
                candidate = tuple(c[i] for i in orbit(h, anchor))
                if candidate in fiber:
                    predicted_affine.add(candidate)
        assert predicted_affine == actual_affine
        if actual_affine:
            affine_mass += len(fiber)

        # Compare the order map at every possible starting position, and
        # allow a successful word to represent ANY preimage of this output.
        phases = [c[i:] + c[:i] for i in range(n)]
        if any(fiber & words_through_length_two(s, phase) for phase in phases):
            word_mass += len(fiber)
        if any(compose(g, q) == compose(s, g) for g in phases):
            swap_mass += len(fiber)
    print(n, len(fibers), accepted, affine_mass, word_mass, swap_mass, sep="\t")


def numeric_certificate():
    n = 256
    f = factorial(n)
    torsion = cube_roots_of_identity(n)
    partitions = [1] + [0] * n
    for part in range(1, n + 1):
        for total in range(part, n + 1):
            partitions[total] += partitions[total - part]
    assert partitions[n] == 365749566870782
    # (conditional probability)^2 <= n^3 p(n) [n^2 I_3(n)/n!].
    assert n**5 * partitions[n] * torsion * 2**468 < f
    print("n=256: exact affine-family success bound on single-cycle outputs < 2^-234.")


if __name__ == "__main__":
    print("n\treachable cycles\taccepted inputs\taffine inputs covered\tshort-word inputs covered\texchange symmetry")
    for size in range(2, 10):
        check_size(size)
    numeric_certificate()
