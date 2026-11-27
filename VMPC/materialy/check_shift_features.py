"""Shift-aware local features of VMPC1 versus the edge hit (VMPC-shift-aware.txt).

Model: P uniform on S_n, S(x) = x+1 mod n, composition
right to left, Q = P S P^2, T = P S P^-1, and H_x : Q(x) = T(x), which holds
exactly when P^3(x) = x.  H0 = Q S^-1 is the shifted output, H0(y) = Q(y-1).
By rotation it suffices to take x = 0.  Write A for P(0) = 0, so that
H = A or B3, where B3 means 0 lies in a 3-cycle of P.

Claims checked here:
 (F) For n >= 5, Pr(Q(0) = d) and Pr(H and Q(0) = d) are the rational
     functions in law_q below; the hit ratio tends to 1 for every d except
     d = 0, where it is 0.
 (G) For n >= 5, with R1 the event H0(0) = 0 (that is, Q(-1) = 0):
       Pr(R1) = (n^2-3n+4)/(n(n-1)(n-2)),  Pr(R1 and A) = 2/(n(n-1)),
       Pr(R1 and H) = (3n-7)/(n(n-1)(n-2)),
     so Pr(H|R1)/Pr(H) = n(3n-7)/(2(n^2-3n+4)) -> 3/2.
 (R) Runs: R_w means H0 fixes -w+1, ..., 0 (Q(-k) = -k+1 for k = 1..w).  The
     leading-order law is Pr(R_w) ~ n^-w, Pr(R_w and A) ~ (w+1) n^-(w+1),
     Pr(R_w and B3) ~ n^-(w+1), hence Pr(H|R_w)/Pr(H) -> (w+2)/2.
 (P) Pairs: F1 = R1 and Q(0) = -2, F2 = R1 and Q(1) = -1.  The near 3-cycles
     0 -> -2 -> -1 -> 0 and 0 -> -1 -> 1 -> 0 force them, and their hit ratios
     tend to 2, the same limit as R_2.  In an exhaustive scan at n = 9 of all
     pairs of conditions Q(y) = z with |y|, |z| <= 3 and coverage at least
     0.3/n^2, F1, F2 and R_2 have the three largest ratios.
 (X) Cross table: among the hits H_u, |u| <= 3, paired with Q(0) = d, only
     (u, d) = (0, 0) and (1, 1) have |n(ratio - 1)| > 2 at n = 12, 13, 14.
FITTED lists exact count formulas found by interpolation and confirmed on
spare sizes; they are conjectures beyond n = 14.  Counts for n <= 9 come from
an exhaustive Python census, and for 8 <= n <= 14 from census_shift_features.c
(embedded below; n = 8 and 9 are checked against Python).
"""
from collections import Counter
from fractions import Fraction
from itertools import combinations, permutations
from math import factorial

UMIN, UMAX, WMAX = -3, 3, 6


def law_q(n, d):
    """(F): (Pr(Q(0) = d), Pr(H and Q(0) = d)) for n >= 5."""
    if d in (0, n - 1):
        p_all = Fraction(n - 2, n * (n - 1))
    else:
        p_all = Fraction(n * n - 3 * n + 4, n * (n - 1) * (n - 2))
    if d == 0:
        p_hit = Fraction(0)
    elif d == n - 1:
        p_hit = Fraction(2 * n - 5, n * (n - 1) * (n - 2))
    elif d == 1:
        p_hit = Fraction(2, n * (n - 1))
    else:
        p_hit = Fraction(2 * n * n - 10 * n + 13, n * (n - 1) * (n - 2) * (n - 3))
    return p_all, p_hit


def law_fixed_point(n):
    """(G): (Pr(R1), Pr(R1 and A), Pr(R1 and H)) for n >= 5."""
    den = n * (n - 1) * (n - 2)
    return (Fraction(n * n - 3 * n + 4, den), Fraction(2, n * (n - 1)),
            Fraction(3 * n - 7, den))


# count = (n-k)! * poly(n), coefficients low to high; exact on every census
# size 8 <= n <= 14, with the number of sizes left over after fitting.
FITTED = {
    ("R2", "all"): (5, [-47, 30, -9, 1]),          # 3 spare sizes
    ("R2", "A"):   (4, [-11, 3]),                  # 5 spare
    ("R2", "H"):   (5, [85, -35, 4]),              # 4 spare
    ("R3", "all"): (7, [1064, -532, 132, -18, 1]), # 2 spare
    ("R3", "A"):   (6, [121, -43, 4]),             # 4 spare
    ("F1", "all"): (5, [-46, 31, -9, 1]),          # 3 spare
    ("F1", "H"):   (5, [72, -33, 4]),              # 4 spare
    ("F2", "all"): (5, [-46, 31, -9, 1]),          # 3 spare
    ("F2", "H"):   (5, [71, -33, 4]),              # 4 spare
}


def fitted_count(feature, kind, n):
    k, coeffs = FITTED[feature, kind]
    return factorial(n - k) * sum(c * n ** i for i, c in enumerate(coeffs))


def census(n):
    """Exhaustive (q0, tab, runs, pairs) in the format of census_shift_features.c."""
    nxt = [(i + 1) % n for i in range(n)]
    q0, tab = [0] * n, {u: [0] * n for u in range(UMIN, UMAX + 1)}
    runs = [[0, 0, 0] for _ in range(WMAX)]
    pairs = [[0, 0], [0, 0]]
    for p in permutations(range(n)):
        d = p[nxt[p[p[0]]]]
        q0[d] += 1
        for u in range(UMIN, UMAX + 1):
            uu = u % n
            if p[p[p[uu]]] == uu:
                tab[u][d] += 1
        w = 0
        while w < WMAX and p[nxt[p[p[(-w - 1) % n]]]] == (-w) % n:
            w += 1
        hit = p[p[p[0]]] == 0
        for k in range(w):
            runs[k][0] += 1
            runs[k][1] += p[0] == 0
            runs[k][2] += hit
        if w:
            if d == n - 2:
                pairs[0][0] += 1
                pairs[0][1] += hit
            if p[nxt[p[p[1]]]] == n - 1:
                pairs[1][0] += 1
                pairs[1][1] += hit
    return q0, tab, [tuple(r) for r in runs], [tuple(r) for r in pairs]


def check_lean_statements(nmax):
    """Exhaustive finite check of the VMPCShiftAware.lean statements with s = S."""
    for n in range(3, nmax + 1):
        s = [(x + 1) % n for x in range(n)]
        for p in permutations(range(n)):
            q = [p[s[p[p[u]]]] for u in range(n)]
            for u in range(n):
                if p[s[u]] == s[u]:
                    assert (q[u] == s[u]) == (p[p[u]] == u)      # fixed_state_iff
                if p[u] == u and q[u] == s[u]:
                    assert p[s[u]] == s[u]                       # run_step
                if p[u] == u and p[s[u]] == s[u]:
                    assert q[u] == s[u]                          # fixed_pair
            for x in range(n):
                a, b = (x - 2) % n, (x - 1) % n
                if len({x, a, b}) == 3 and p[x] == a and p[a] == b and p[b] == x:
                    assert q[b] == x and q[x] == a               # near_cycle_left
                a, b = (x - 1) % n, (x + 1) % n
                if len({x, a, b}) == 3 and p[x] == a and p[a] == b and p[b] == x:
                    assert q[a] == x and q[b] == a               # near_cycle_split
    print(f"Lean statements of VMPCShiftAware.lean hold exhaustively for 3 <= n <= {nmax}")


def pair_scan(n, radius=3, min_cov=Fraction(3, 10)):
    """Ratios of all pairs of conditions Q(y) = z with |y|, |z| <= radius."""
    nxt = [(i + 1) % n for i in range(n)]
    labels = list(range(-radius, radius + 1))
    count, hits = Counter(), Counter()
    for p in permutations(range(n)):
        hit = p[p[p[0]]] == 0
        held = []
        for y in labels:
            z = p[nxt[p[p[y % n]]]]
            for t in labels:
                if z == t % n:
                    held.append((y, t))
        for a, b in combinations(held, 2):
            count[a, b] += 1
            hits[a, b] += hit
    total = factorial(n)
    rows = sorted(((Fraction(hits[k], c) * n / 2, k) for k, c in count.items()
                   if Fraction(c * n * n, total) >= min_cov), reverse=True)
    return rows


C_CENSUS = {
    8: ([4320, 5280, 5280, 5280, 5280, 5280, 5280, 4320],
         {-3: [816, 1410, 1356, 1356, 1338, 1368, 1338, 1098], -2: [816, 1410, 1356, 1356, 1356, 1338, 1368, 1080], -1: [960, 1368, 1314, 1314, 1314, 1314, 1296, 1200], 0: [0, 1440, 1464, 1464, 1464, 1464, 1464, 1320], 1: [720, 2040, 1248, 1266, 1266, 1266, 1266, 1008], 2: [816, 1392, 1368, 1338, 1356, 1356, 1356, 1098], 3: [816, 1410, 1338, 1368, 1338, 1356, 1356, 1098]},
         [(5280, 1440, 2040), (774, 312, 366), (136, 66, 74), (27, 16, 16), (7, 4, 4), (3, 2, 2)],
         [(828, 384), (828, 378)]),
    9: ([35280, 41760, 41760, 41760, 41760, 41760, 41760, 41760, 35280],
         {-3: [6240, 9720, 9480, 9480, 9480, 9360, 9600, 9360, 7920], -2: [6240, 9720, 9480, 9480, 9480, 9480, 9360, 9600, 7800], -1: [7200, 9480, 9240, 9240, 9240, 9240, 9240, 9120, 8640], 0: [0, 10080, 10200, 10200, 10200, 10200, 10200, 10200, 9360], 1: [5760, 14400, 8760, 8880, 8880, 8880, 8880, 8880, 7320], 2: [6240, 9600, 9600, 9360, 9480, 9480, 9480, 9480, 7920], 3: [6240, 9720, 9360, 9600, 9360, 9480, 9480, 9480, 7920]},
         [(41760, 10080, 14400), (5352, 1920, 2256), (814, 348, 400), (147, 72, 76), (34, 16, 19), (13, 4, 6)],
         [(5592, 2376), (5592, 2352)]),
    10: ([322560, 372960, 372960, 372960, 372960, 372960, 372960, 372960, 372960, 322560],
         {-3: [53280, 77160, 75840, 75840, 75840, 75840, 75000, 77040, 75000, 64920], -2: [53280, 77160, 75840, 75840, 75840, 75840, 75840, 75000, 77040, 64080], -1: [60480, 75600, 74280, 74280, 74280, 74280, 74280, 74280, 73440, 70560], 0: [0, 80640, 81360, 81360, 81360, 81360, 81360, 81360, 81360, 75600], 1: [50400, 115920, 70560, 71400, 71400, 71400, 71400, 71400, 71400, 60480], 2: [53280, 76320, 77040, 75000, 75840, 75840, 75840, 75840, 75840, 64920], 3: [53280, 77160, 75000, 77040, 75000, 75840, 75840, 75840, 75840, 64920]},
         [(372960, 80640, 115920), (42360, 13680, 16200), (5664, 2184, 2544), (855, 386, 414), (151, 75, 83), (32, 16, 16)],
         [(43680, 17040), (43680, 16920)]),
    11: ([3265920, 3709440, 3709440, 3709440, 3709440, 3709440, 3709440, 3709440, 3709440, 3709440, 3265920],
         {-3: [504000, 691920, 683280, 683280, 683280, 683280, 683280, 676800, 695520, 676800, 596160], -2: [504000, 691920, 683280, 683280, 683280, 683280, 683280, 683280, 676800, 695520, 589680], -1: [564480, 680400, 671760, 671760, 671760, 671760, 671760, 671760, 671760, 665280, 645120], 0: [0, 725760, 730800, 730800, 730800, 730800, 730800, 730800, 730800, 730800, 685440], 1: [483840, 1048320, 640080, 646560, 646560, 646560, 646560, 646560, 646560, 646560, 559440], 2: [504000, 685440, 695520, 676800, 683280, 683280, 683280, 683280, 683280, 683280, 596160], 3: [504000, 691920, 676800, 695520, 676800, 683280, 683280, 683280, 683280, 683280, 596160]},
         [(3709440, 725760, 1048320), (378000, 110880, 132480), (44808, 15840, 18576), (5870, 2448, 2676), (879, 416, 460), (166, 80, 84)],
         [(386640, 138960), (386640, 138240)]),
    12: ([36288000, 40642560, 40642560, 40642560, 40642560, 40642560, 40642560, 40642560, 40642560, 40642560, 40642560, 36288000],
         {-3: [5241600, 6909840, 6844320, 6844320, 6844320, 6844320, 6844320, 6844320, 6788880, 6975360, 6788880, 6063120], -2: [5241600, 6909840, 6844320, 6844320, 6844320, 6844320, 6844320, 6844320, 6844320, 6788880, 6975360, 6007680], -1: [5806080, 6814080, 6748560, 6748560, 6748560, 6748560, 6748560, 6748560, 6748560, 6748560, 6693120, 6531840], 0: [0, 7257600, 7297920, 7297920, 7297920, 7297920, 7297920, 7297920, 7297920, 7297920, 7297920, 6894720], 1: [5080320, 10523520, 6451200, 6506640, 6506640, 6506640, 6506640, 6506640, 6506640, 6506640, 6506640, 5725440], 2: [5241600, 6854400, 6975360, 6788880, 6844320, 6844320, 6844320, 6844320, 6844320, 6844320, 6844320, 6063120], 3: [5241600, 6909840, 6788880, 6975360, 6788880, 6844320, 6844320, 6844320, 6844320, 6844320, 6844320, 6063120]},
         [(40642560, 7257600, 10523520), (3754800, 1008000, 1214640), (398400, 130320, 153120), (46122, 17832, 19776), (6018, 2670, 2950), (946, 440, 465)],
         [(3820320, 1270080), (3820320, 1265040)]),
    13: ([439084800, 486259200, 486259200, 486259200, 486259200, 486259200, 486259200, 486259200, 486259200, 486259200, 486259200, 486259200, 439084800],
         {-3: [59512320, 76003200, 75438720, 75438720, 75438720, 75438720, 75438720, 75438720, 75438720, 74914560, 76930560, 74914560, 67656960], -2: [59512320, 76003200, 75438720, 75438720, 75438720, 75438720, 75438720, 75438720, 75438720, 75438720, 74914560, 76930560, 67132800], -1: [65318400, 75116160, 74551680, 74551680, 74551680, 74551680, 74551680, 74551680, 74551680, 74551680, 74551680, 74027520, 72576000], 0: [0, 79833600, 80196480, 80196480, 80196480, 80196480, 80196480, 80196480, 80196480, 80196480, 80196480, 80196480, 76204800], 1: [58060800, 116121600, 71487360, 72011520, 72011520, 72011520, 72011520, 72011520, 72011520, 72011520, 72011520, 72011520, 64229760], 2: [59512320, 75479040, 76930560, 74914560, 75438720, 75438720, 75438720, 75438720, 75438720, 75438720, 75438720, 75438720, 67656960], 3: [59512320, 76003200, 74914560, 76930560, 74914560, 75438720, 75438720, 75438720, 75438720, 75438720, 75438720, 75438720, 67656960]},
         [(486259200, 79833600, 116121600), (41086080, 10160640, 12337920), (3939120, 1199520, 1411200), (409320, 147360, 165312), (46994, 19620, 21744), (6282, 2842, 3040)],
         [(41650560, 12862080), (41650560, 12821760)]),
    14: ([5748019200, 6306854400, 6306854400, 6306854400, 6306854400, 6306854400, 6306854400, 6306854400, 6306854400, 6306854400, 6306854400, 6306854400, 6306854400, 5748019200],
         {-3: [733017600, 912643200, 907200000, 907200000, 907200000, 907200000, 907200000, 907200000, 907200000, 907200000, 901756800, 925344000, 901756800, 821923200], -2: [733017600, 912643200, 907200000, 907200000, 907200000, 907200000, 907200000, 907200000, 907200000, 907200000, 907200000, 901756800, 925344000, 816480000], -1: [798336000, 903571200, 898128000, 898128000, 898128000, 898128000, 898128000, 898128000, 898128000, 898128000, 898128000, 898128000, 892684800, 878169600], 0: [0, 958003200, 961632000, 961632000, 961632000, 961632000, 961632000, 961632000, 961632000, 961632000, 961632000, 961632000, 961632000, 918086400], 1: [718502400, 1397088000, 863654400, 869097600, 869097600, 869097600, 869097600, 869097600, 869097600, 869097600, 869097600, 869097600, 869097600, 783820800], 2: [733017600, 907200000, 925344000, 901756800, 907200000, 907200000, 907200000, 907200000, 907200000, 907200000, 907200000, 907200000, 907200000, 821923200], 3: [733017600, 912643200, 901756800, 925344000, 901756800, 907200000, 907200000, 907200000, 907200000, 907200000, 907200000, 907200000, 907200000, 821923200]},
         [(6306854400, 958003200, 1397088000), (490976640, 112492800, 137531520), (42900480, 12216960, 14394240), (4044360, 1362960, 1542240), (414000, 163272, 181128), (48478, 21012, 22636)],
         [(496419840, 142974720), (496419840, 142611840)]),
}


def check_all(data):
    for n, (q0, tab, runs, pairs) in sorted(data.items()):
        total = factorial(n)
        assert sum(q0) == total
        for d in range(n):
            assert (Fraction(q0[d], total), Fraction(tab[0][d], total)) == law_q(n, d), (n, d)
        r1 = runs[0]
        assert (Fraction(r1[0], total), Fraction(r1[1], total),
                Fraction(r1[2], total)) == law_fixed_point(n), n
        assert tab[1][1] == r1[2]             # rotation: H at 1 with Q(0)=1 is H with R1
        if n >= 8:
            actual = {("R2", "all"): runs[1][0], ("R2", "A"): runs[1][1],
                      ("R2", "H"): runs[1][2], ("R3", "all"): runs[2][0],
                      ("R3", "A"): runs[2][1], ("F1", "all"): pairs[0][0],
                      ("F1", "H"): pairs[0][1], ("F2", "all"): pairs[1][0],
                      ("F2", "H"): pairs[1][1]}
            for key, value in actual.items():
                assert value == fitted_count(*key, n), (n, key)
        if n >= 12:
            flagged = {(u, d) for u in range(UMIN, UMAX + 1) for d in range(n)
                       if abs(Fraction(tab[u][d], q0[d]) * n / 2 - 1) * n > 2}
            assert flagged == {(0, 0), (1, 1)}, (n, flagged)
    print(f"(F), (G) exact for n = {min(data)}..{max(data)}; FITTED counts exact for "
          f"every census size n >= 8; (X) only (u,d) = (0,0), (1,1) flagged at n = 12..14")
    for key, (k, coeffs) in FITTED.items():
        feature, kind = key
        lead = coeffs[-1]
        degree_gap = k - (len(coeffs) - 1)     # count ~ lead * n! / n^gap
        if kind == "all":
            assert lead == 1 and degree_gap == (3 if feature == "R3" else 2), key
        if feature in ("R2", "R3") and kind == "A":
            assert lead == int(feature[1]) + 1 and degree_gap == int(feature[1]) + 1
        if kind == "H":
            assert lead == 4 and degree_gap == 3, key
    print("fitted leading terms: Pr ~ n^-w for R_w, F1, F2; Pr(R2 and A) ~ 3/n^3, "
          "Pr(R3 and A) ~ 4/n^4, Pr(R2, F1 or F2 with H) ~ 4/n^3 (ratio limit 2)")


def report(data):
    n = max(data)
    print(f"Value of Q(0): hit ratio Pr(H|Q(0)=d)/Pr(H) at n = {n}")
    for d, label in ((0, "d=0"), (n - 1, "d=-1"), (1, "d=1"), (2, "2<=d<=n-2")):
        p_all, p_hit = law_q(n, d)
        print(f"  {label:10s} {float(p_hit / p_all * n / 2):.4f}")
    print("  expansions: 0;  1 + 3/(2n);  1 + 1/n;  1 + 1/n")
    print("H0 fixes 0 (R1): ratio n(3n-7)/(2(n^2-3n+4))")
    for m in (10, 14, 20, 100, 1000, 10 ** 6):
        p, pa, ph = law_fixed_point(m)
        print(f"  n={m:<8d} coverage*n = {float(p * m):.4f}  ratio = {float(ph / p * m / 2):.5f}  "
              f"n*Pr(A | R1) = {float(pa / p * m):.4f}")
    print("Runs R_w (leading order: n Pr(A|R_w) -> w+1, n Pr(B3|R_w) -> 1, ratio -> (w+2)/2)")
    for w in range(1, WMAX + 1):
        count, with_a, with_h = data[n][2][w - 1]
        print(f"  w={w}: n={n} ratio {float(Fraction(with_h, count) * n / 2):.3f} "
              f"(limit {(w + 2) / 2:.1f}), n Pr(A|R_w) {n * with_a / count:.2f}, "
              f"n Pr(B3|R_w) {n * (with_h - with_a) / count:.2f}, "
              f"n^w Pr(R_w) {count * n ** w / factorial(n):.2f}")
    print("Pairs at coverage n^-2 (limit 2 each)")
    for m in (10, 14, 100, 1000):
        cells = []
        for feature in ("R2", "F1", "F2"):
            ratio = Fraction(fitted_count(feature, "H", m), fitted_count(feature, "all", m)) * m / 2
            cells.append(f"{feature} {float(ratio):.4f}")
        print(f"  n={m:<5d} " + ", ".join(cells))


if __name__ == "__main__":
    check_lean_statements(7)
    data = {n: census(n) for n in range(5, 10)}
    for n, rows in C_CENSUS.items():
        if n in data:
            assert data[n] == rows, f"C census disagrees with Python at n = {n}"
        data[n] = rows
    print(f"Python census n = 5..9; C census rows n = {min(C_CENSUS)}..{max(C_CENSUS)} "
          f"(agree with Python at n = 8, 9)")
    check_all(data)
    rows = pair_scan(9)
    top = {k for _, k in rows[:3]}
    assert top == {((-1, 0), (0, -2)), ((-2, -1), (-1, 0)), ((-1, 0), (1, -1))}, rows[:4]
    assert rows[2][0] - rows[3][0] > Fraction(15, 100)
    print("(P) pair scan at n = 9: top three are F1, R_2, F2 with ratios "
          + ", ".join(f"{float(r):.3f}" for r, _ in rows[:3])
          + f"; next {float(rows[3][0]):.3f}")
    report(data)
