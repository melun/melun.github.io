"""Do the shift-aware local signals add up?  (VMPC-aggregation.txt)

Model: P uniform on S_n, S(x) = x+1 mod n, composition
right to left, Q = P S P^2, T = P S P^-1, H0 = Q S^-1, and H : Q(0) = T(0),
equivalently P^3(0) = 0.  A means P(0) = 0.

Claims checked here:
 (E) Exact counts of the local features of VMPC-shift-aware.txt, for every
     size in local-feature-counts.txt (8 <= n <= 40, made by
     count_local_features.c).  The features are R1, R2, R3 (H0 fixes the last
     w labels up to 0) and F1, F2, each alone, with A, and with H.  Every
     formula in EXACT holds at every size (R3 with H from n = 10).  The
     leading coefficients give hit ratios (w+2)/2 for R_w and 2 for F1, F2.
 (L) Best local rule.  Among rules that guess T(0) from the radius-1 view of
     Q at 0 (visibility 2, as in census_aggregation.c) by one of 20
     describable labels, the Bayes-optimal expected number of correct hidden
     edges E_best(n) exceeds the 2 of Q.  The excess decreases at every size
     8 <= n <= 13, with 2.5 < n (E_best - 2) < 3.5.  Using Q itself gives
     exactly 2.
 (P) Fixed-point detection.  Over views with coverage at least 1/(2n^3),
     the largest posterior of A is below 4.2/n at every size 8 <= n <= 13.
 (G) Global fixed points.  E #fix(H0) = (n^2-3n+4)/((n-1)(n-2)) and
     E #fix(P) = 1.  The covariance of #fix(H0) and #fix(P), and the total-
     variation distance of their joint law from the product of the marginals,
     decrease at every size 8 <= n <= 13, with n*Cov < 1.6 and n*TV < 0.5.
Python recomputes (L), (P) and (G) exhaustively for n = 6..9 and checks the
embedded C rows at n = 8 and 9.
"""
import os
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import permutations
from math import factorial

R = 2
BASE = 2 * R + 3
ND = 2 * R + 1 + 3 * (2 * R + 1)
Q0 = 2 * R + 1 + (2 * R + 1) * 1 + R          # description "Q(0) + 0"

# count = (n-k)! * poly(n), coefficients low to high, valid from n0 on.
EXACT = {
    ("R1", "all"): (3, [4, -3, 1], 8),
    ("R1", "A"):   (2, [2], 8),
    ("R1", "H"):   (3, [-7, 3], 8),
    ("R2", "all"): (5, [-47, 30, -9, 1], 8),
    ("R2", "A"):   (4, [-11, 3], 8),
    ("R2", "H"):   (5, [85, -35, 4], 8),
    ("R3", "all"): (7, [1064, -532, 132, -18, 1], 8),
    ("R3", "A"):   (6, [121, -43, 4], 8),
    ("R3", "H"):   (7, [-1316, 564, -89, 5], 10),
    ("F1", "all"): (5, [-46, 31, -9, 1], 8),
    ("F1", "A"):   (4, [-7, 2], 8),
    ("F1", "H"):   (5, [72, -33, 4], 8),
    ("F2", "all"): (5, [-46, 31, -9, 1], 8),
    ("F2", "A"):   (4, [-7, 2], 8),
    ("F2", "H"):   (5, [71, -33, 4], 8),
}


def exact_count(key, n):
    k, coeffs, _ = EXACT[key]
    return factorial(n - k) * sum(c * n ** i for i, c in enumerate(coeffs))


def load_feature_counts(path):
    counts = {}
    for line in open(path):
        fields = line.split()
        feature, kind, n = fields[0], fields[1], int(fields[2])
        counts[feature, kind, n] = sum(int(c) * factorial(n - int(m))
                                       for m, c in (t.split(":") for t in fields[3:]))
    return counts


def check_feature_counts(path):
    counts = load_feature_counts(path)
    sizes = Counter()
    for (feature, kind, n), value in counts.items():
        key = (feature, kind)
        if EXACT[key] is not None and n >= EXACT[key][2]:
            assert value == exact_count(key, n), (key, n)
            sizes[key] += 1
    assert all(sizes[key] >= 25 for key in EXACT if EXACT[key] is not None), sizes
    for feature, w in (("R1", 1), ("R2", 2), ("R3", 3), ("F1", 2), ("F2", 2)):
        k_all, c_all, _ = EXACT[feature, "all"]
        k_h, c_h, _ = EXACT[feature, "H"]
        assert c_all[-1] == 1 and k_all - (len(c_all) - 1) == w          # Pr ~ n^-w
        assert k_h - (len(c_h) - 1) == w + 1                             # Pr(and H) ~ c n^-(w+1)
        expected = {"R1": 3, "R2": 4, "R3": 5, "F1": 4, "F2": 4}[feature]
        assert c_h[-1] == expected
    lo, hi = min(n for _, _, n in counts), max(n for _, _, n in counts)
    print(f"(E) every exact feature formula holds at every listed size {lo} <= n <= {hi} "
          f"(at least {min(sizes.values())} sizes each); hit-ratio limits "
          f"R1 3/2, R2 2, R3 5/2, F1 2, F2 2")


def signed(v, n):
    d = v % n
    return d - n if d > n // 2 else d


def view_census(n):
    """Python version of census_aggregation.c: (best, base, maxA, joint)."""
    nxt = [(i + 1) % n for i in range(n)]
    total, fix_a = Counter(), Counter()
    hits = defaultdict(lambda: [0] * ND)
    joint = Counter()
    for p in permutations(range(n)):
        q = [p[nxt[p[p[y]]]] for y in range(n)]
        t0 = p[nxt[p.index(0)]]
        vals = [q[n - 1], q[0], q[1]]
        far = [not -R <= signed(v, n) <= R for v in vals]
        digits = [2 * R + 1 if far[i] else signed(vals[i], n) + R for i in range(3)]
        for i, j in ((0, 1), (0, 2), (1, 2)):
            if far[i] and far[j]:
                d = signed(vals[j] - vals[i], n)
                digits.append(2 * R + 1 if not -R <= d <= R else d + R)
            else:
                digits.append(2 * R + 2)
        code = 0
        for d in digits:
            code = code * BASE + d
        total[code] += 1
        fix_a[code] += p[0] == 0
        h = hits[code]
        for j in range(-R, R + 1):
            if j % n == t0:
                h[j + R] += 1
        for i in range(3):
            for j in range(-R, R + 1):
                if (vals[i] + j) % n == t0:
                    h[2 * R + 1 + (2 * R + 1) * i + j + R] += 1
        fh = sum(q[(y - 1) % n] == y for y in range(n))
        fp = sum(p[y] == y for y in range(n))
        joint[fh, fp] += 1
    best = sum(max(h) for h in hits.values())
    base = sum(h[Q0] for h in hits.values())
    tot = factorial(n)
    max_a = max((Fraction(fix_a[c] * n, total[c]) for c in total if 2 * total[c] * n ** 3 >= tot),
                default=Fraction(0))
    return best, base, (max_a.numerator, max_a.denominator), dict(joint)


AGG_C = {
    8: (12231, 10080, (39, 10), {(0, 0): 5461, (0, 1): 5904, (0, 2): 2544, (0, 3): 368, (0, 4): 12, (1, 0): 5248, (1, 1): 5504, (1, 2): 2576, (1, 3): 944, (1, 4): 144, (2, 0): 2816, (2, 1): 2784, (2, 2): 1732, (2, 3): 688, (2, 4): 168, (2, 5): 32, (3, 0): 960, (3, 1): 560, (3, 2): 416, (3, 3): 304, (3, 4): 64, (3, 5): 64, (4, 0): 332, (4, 1): 80, (4, 2): 88, (4, 3): 160, (4, 4): 242, (5, 2): 64, (5, 5): 16, (6, 0): 16, (6, 6): 28, (8, 8): 1}),
    9: (93895, 80640, (918, 229), {(0, 0): 47766, (0, 1): 53334, (0, 2): 22338, (0, 3): 4200, (0, 4): 216, (1, 0): 50148, (1, 1): 50787, (1, 2): 25452, (1, 3): 8244, (1, 4): 1314, (1, 5): 54, (2, 0): 24570, (2, 1): 21510, (2, 2): 12978, (2, 3): 5382, (2, 4): 2106, (2, 5): 324, (3, 0): 8178, (3, 1): 6282, (3, 2): 5112, (3, 3): 3552, (3, 4): 1188, (3, 5): 252, (3, 6): 60, (4, 0): 2304, (4, 1): 1386, (4, 2): 756, (4, 3): 684, (4, 4): 504, (4, 5): 90, (4, 6): 90, (5, 0): 396, (5, 1): 198, (5, 2): 108, (5, 3): 108, (5, 4): 216, (5, 5): 414, (6, 0): 90, (6, 3): 90, (6, 6): 18, (7, 0): 36, (7, 7): 36, (9, 0): 8, (9, 9): 1}),
    10: (826984, 725760, (105, 26), {(0, 0): 486943, (0, 1): 528820, (0, 2): 229580, (0, 3): 46260, (0, 4): 3810, (0, 5): 48, (1, 0): 486220, (1, 1): 503760, (1, 2): 251160, (1, 3): 80500, (1, 4): 15540, (1, 5): 960, (2, 0): 251590, (2, 1): 224320, (2, 2): 132025, (2, 3): 60740, (2, 4): 18750, (2, 5): 3120, (2, 6): 150, (3, 0): 83140, (3, 1): 62520, (3, 2): 41780, (3, 3): 25020, (3, 4): 9420, (3, 5): 4040, (3, 6): 600, (4, 0): 21580, (4, 1): 13040, (4, 2): 10290, (4, 3): 8840, (4, 4): 6820, (4, 5): 1860, (4, 6): 350, (4, 7): 100, (5, 0): 4648, (5, 1): 2020, (5, 2): 2300, (5, 3): 980, (5, 4): 1060, (5, 5): 780, (5, 6): 120, (5, 7): 120, (6, 0): 790, (6, 1): 400, (6, 2): 350, (6, 3): 140, (6, 4): 130, (6, 5): 280, (6, 6): 670, (7, 0): 20, (7, 1): 80, (7, 4): 120, (7, 7): 20, (8, 0): 30, (8, 8): 45, (10, 10): 1}),
    11: (8144466, 7257600, (4125, 1016), {(0, 0): 5347264, (0, 1): 5817702, (0, 2): 2555344, (0, 3): 555038, (0, 4): 56210, (0, 5): 1760, (1, 0): 5408106, (1, 1): 5483027, (1, 2): 2757810, (1, 3): 897050, (1, 4): 178618, (1, 5): 17094, (1, 6): 264, (2, 0): 2716076, (2, 1): 2467036, (2, 2): 1418406, (2, 3): 631356, (2, 4): 197340, (2, 5): 38236, (2, 6): 2640, (3, 0): 915860, (3, 1): 735504, (3, 2): 478280, (3, 3): 269005, (3, 4): 120252, (3, 5): 36036, (3, 6): 6160, (3, 7): 330, (4, 0): 238194, (4, 1): 153956, (4, 2): 108768, (4, 3): 74404, (4, 4): 43538, (4, 5): 14960, (4, 6): 7040, (4, 7): 990, (5, 0): 49016, (5, 1): 24398, (5, 2): 20262, (5, 3): 16324, (5, 4): 14454, (5, 5): 12474, (5, 6): 2728, (5, 7): 462, (5, 8): 154, (6, 0): 8602, (6, 1): 2794, (6, 2): 2794, (6, 3): 3674, (6, 4): 1232, (6, 5): 1562, (6, 6): 1144, (6, 7): 154, (6, 8): 154, (7, 0): 1188, (7, 1): 154, (7, 2): 528, (7, 3): 594, (7, 4): 176, (7, 5): 154, (7, 6): 352, (7, 7): 1034, (8, 0): 264, (8, 2): 88, (8, 5): 154, (8, 8): 22, (9, 9): 55, (11, 11): 1}),
    12: (88522416, 79833600, (261, 64), {(0, 0): 64400321, (0, 1): 69504288, (0, 2): 31030176, (0, 3): 7094624, (0, 4): 822438, (0, 5): 39552, (0, 6): 320, (1, 0): 64622592, (1, 1): 65536032, (1, 2): 32866440, (1, 3): 10785840, (1, 4): 2275704, (1, 5): 256272, (1, 6): 9600, (2, 0): 32707152, (2, 1): 30011736, (2, 2): 16988394, (2, 3): 7357176, (2, 4): 2303820, (2, 5): 456432, (2, 6): 47700, (2, 7): 864, (3, 0): 10995408, (3, 1): 8851176, (3, 2): 5556408, (3, 3): 3028000, (3, 4): 1290000, (3, 5): 405696, (3, 6): 78080, (3, 7): 5760, (4, 0): 2796264, (4, 1): 1931016, (4, 2): 1376628, (4, 3): 893544, (4, 4): 493647, (4, 5): 215160, (4, 6): 62400, (4, 7): 10920, (4, 8): 630, (5, 0): 571968, (5, 1): 330384, (5, 2): 249024, (5, 3): 175704, (5, 4): 125088, (5, 5): 71016, (5, 6): 22296, (5, 7): 11448, (5, 8): 1512, (6, 0): 102804, (6, 1): 43752, (6, 2): 36372, (6, 3): 29792, (6, 4): 25008, (6, 5): 22512, (6, 6): 21884, (6, 7): 3816, (6, 8): 588, (6, 9): 224, (7, 0): 15312, (7, 1): 5904, (7, 2): 3816, (7, 3): 3672, (7, 4): 5664, (7, 5): 1512, (7, 6): 2208, (7, 7): 1608, (7, 8): 192, (7, 9): 192, (8, 0): 2550, (8, 1): 552, (8, 2): 168, (8, 3): 672, (8, 4): 966, (8, 5): 216, (8, 6): 180, (8, 7): 432, (8, 8): 1533, (9, 0): 336, (9, 3): 96, (9, 6): 192, (9, 9): 24, (10, 0): 132, (10, 10): 66, (12, 0): 2, (12, 12): 1}),
    13: (1052086320, 958003200, (12012, 2935), {(0, 0): 837877364, (0, 1): 900433898, (0, 2): 406273192, (0, 3): 96885594, (0, 4): 12449268, (0, 5): 761956, (0, 6): 14820, (1, 0): 841617764, (1, 1): 849516551, (1, 2): 426584184, (1, 3): 140530572, (1, 4): 30666844, (1, 5): 3874728, (1, 6): 216112, (1, 7): 2080, (2, 0): 423328178, (2, 1): 391811186, (2, 2): 218669620, (2, 3): 92982084, (2, 4): 28968134, (2, 5): 6110520, (2, 6): 728520, (2, 7): 31200, (3, 0): 142704328, (3, 1): 118043016, (3, 2): 72556666, (3, 3): 37943334, (3, 4): 15812550, (3, 5): 4886752, (3, 6): 964340, (3, 7): 106080, (3, 8): 2184, (4, 0): 36312562, (4, 1): 25786228, (4, 2): 17413942, (4, 3): 10629892, (4, 4): 5693324, (4, 5): 2350920, (4, 6): 751660, (4, 7): 142740, (4, 8): 10920, (5, 0): 7455968, (5, 1): 4476498, (5, 2): 3299686, (5, 3): 2378142, (5, 4): 1543594, (5, 5): 856765, (5, 6): 359684, (5, 7): 100464, (5, 8): 18018, (5, 9): 1092, (6, 0): 1278498, (6, 1): 637026, (6, 2): 524186, (6, 3): 389168, (6, 4): 268320, (6, 5): 201422, (6, 6): 110604, (6, 7): 31746, (6, 8): 17654, (6, 9): 2184, (7, 0): 189982, (7, 1): 78546, (7, 2): 65234, (7, 3): 54912, (7, 4): 42016, (7, 5): 37050, (7, 6): 33644, (7, 7): 36972, (7, 8): 5148, (7, 9): 728, (7, 10): 312, (8, 0): 25428, (8, 1): 9230, (8, 2): 8944, (8, 3): 4966, (8, 4): 4654, (8, 5): 8450, (8, 6): 1820, (8, 7): 3016, (8, 8): 2184, (8, 9): 234, (8, 10): 234, (9, 0): 2652, (9, 1): 728, (9, 2): 806, (9, 3): 182, (9, 4): 832, (9, 5): 1508, (9, 6): 260, (9, 7): 208, (9, 8): 520, (9, 9): 2197, (10, 0): 208, (10, 1): 26, (10, 4): 104, (10, 7): 234, (10, 10): 26, (11, 11): 78, (13, 13): 1}),
}


def check_local_and_global(data):
    previous = None
    for n in sorted(data):
        best, base, (a_num, a_den), joint = data[n]
        tot = factorial(n)
        assert Fraction(base * n, tot) == 2                      # Q gives exactly 2
        e_best = Fraction(best * n, tot)
        assert sum(joint.values()) == tot
        e_h = Fraction(sum(h * c for (h, _), c in joint.items()), tot)
        e_p = Fraction(sum(p * c for (_, p), c in joint.items()), tot)
        e_hp = Fraction(sum(h * p * c for (h, p), c in joint.items()), tot)
        assert e_h == Fraction(n * n - 3 * n + 4, (n - 1) * (n - 2)) and e_p == 1
        cov = e_hp - e_h * e_p
        mh, mp = Counter(), Counter()
        for (h, p), c in joint.items():
            mh[h] += c
            mp[p] += c
        tv = sum(abs(Fraction(joint.get((h, p), 0), tot) - Fraction(mh[h] * mp[p], tot * tot))
                 for h in mh for p in mp) / 2
        stats = (e_best - 2, cov, tv)
        if n >= 8:
            assert Fraction(5, 2) < n * (e_best - 2) < Fraction(7, 2), n
            assert Fraction(a_num, a_den) < Fraction(42, 10), n
            assert 0 < n * cov < Fraction(16, 10) and n * tv < Fraction(1, 2), n
            if previous is not None:
                assert all(s < t for s, t in zip(stats, previous)), n
            previous = stats
        data[n] = (e_best, Fraction(a_num, a_den), cov, tv)
    return data


def report(data):
    print("  n   E_best (Q gives 2)   n(E_best-2)   max n*Pr(A|view)   n*Cov(fixH0,fixP)   n*TV")
    for n, (e_best, max_a, cov, tv) in sorted(data.items()):
        print(f" {n:2d}   {float(e_best):.5f}            {float(n * (e_best - 2)):.4f}        "
              f"{float(max_a):.3f}              {float(n * cov):.4f}              {float(n * tv):.4f}")


if __name__ == "__main__":
    here = os.path.dirname(os.path.abspath(__file__))
    check_feature_counts(os.path.join(here, "local-feature-counts.txt"))
    data = {n: view_census(n) for n in range(6, 10)}
    for n, row in AGG_C.items():
        if n in data:
            assert data[n] == row, f"C census disagrees with Python at n = {n}"
        data[n] = row
    print(f"(L),(P),(G) Python census n = 6..9; C rows n = {min(AGG_C)}..{max(AGG_C)} "
          f"(agree with Python at n = 8, 9)")
    report(check_local_and_global(data))
    print("(L) the best radius-1 local rule beats Q by a margin that shrinks like 1/n; "
          "(P) local fixed-point posteriors stay O(1/n); "
          "(G) fixed points of H0 and of P decouple")
