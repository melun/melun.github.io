"""Count Kulesza's two section 3.1 families for uniform VMPC1 input."""
from fractions import Fraction
from itertools import permutations
from math import factorial, gcd


def counts(n):
    points = range(n)
    inv_inputs = [1, 1]
    for size in range(2, n + 1):
        inv_inputs.append(inv_inputs[-1] + (size - 1) * inv_inputs[-2])
    # Rotation by a squares to the identity exactly when 2a = 0 mod n.
    family_size = inv_inputs[n] + n - gcd(n, 2)

    rotations = {tuple((x + a) % n for x in points) for a in points}
    rotational_images = {
        tuple((x + 3 * a + 1) % n for x in points) for a in points
    }
    assert len(rotational_images) == n // gcd(n, 3)
    expected_images = set()
    recognized_images = set()
    family_count = covered_count = 0

    for p in permutations(points):
        output = tuple(p[(p[p[x]] + 1) % n] for x in points)
        in_family = p in rotations or all(p[p[x]] == x for x in points)
        if in_family:
            family_count += 1
            expected_images.add(output)
        # Composing the output with the backward shift gives the candidate
        # involution. Test its square at every point.
        has_involution = all(output[output[x - 1] - 1] == x for x in points)
        if has_involution or output in rotational_images:
            recognized_images.add(output)
            covered_count += 1

    assert family_count == family_size
    assert recognized_images == expected_images
    return family_count, covered_count, Fraction(covered_count, factorial(n))


if __name__ == "__main__":
    print("n  inputs in families  inputs sharing their outputs  fraction")
    for n in range(2, 11):
        print(n, *counts(n))
