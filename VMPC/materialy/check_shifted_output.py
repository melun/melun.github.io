"""Exact coverage of VMPC1 outputs for shifted-output repairs and the shifted-cube control."""
from itertools import permutations
from math import comb, factorial


def census(n):
    points = range(n)
    exact_outputs = set()
    repairable_outputs = set()
    common_cube_outputs = set()
    original_agreements = 0
    short_cycle_inputs = 0
    three_change_inputs = 0

    def output(p):
        return bytes(p[(p[a] + 1) % n] for a in p)

    for p in permutations(points):
        q = output(p)
        matches = sum(p[(x + 1) % n] == q[x] for x in points)
        assert matches == sum(p[p[x]] == x for x in points)
        original_agreements += matches
        square_offset = p[p[0]]
        if all(p[p[x]] == (x + square_offset) % n for x in points):
            assert all(q[x] == p[p[p[(x + 1) % n]]] for x in points)
            common_cube_outputs.add(q)
        if matches == n:
            short_cycle_inputs += 1
            exact_outputs.add(q)
        if matches >= n - 3:
            three_change_inputs += 1
            repairable_outputs.add(q)

    # Count uniform inputs, including those sharing an output with the families.
    exact = repaired = cube_covered = 0
    for p in permutations(points):
        q = output(p)
        exact += q in exact_outputs
        repaired += q in repairable_outputs
        cube_covered += q in common_cube_outputs

    involutions = [1, 1]
    for j in range(2, n + 1):
        involutions.append(involutions[-1] + (j - 1) * involutions[-2])
    expected = involutions[n]
    if n >= 3:
        expected += 2 * comb(n, 3) * involutions[n - 3]
    assert short_cycle_inputs == involutions[n]
    assert three_change_inputs == expected
    assert original_agreements == 2 * factorial(n)
    return short_cycle_inputs, three_change_inputs, exact, repaired, cube_covered, factorial(n)


if __name__ == "__main__":
    print("n input_exact input_within_3 covered_exact covered_within_3 common_cube_covered total_inputs")
    for n in range(2, 11):
        print(n, *census(n))
