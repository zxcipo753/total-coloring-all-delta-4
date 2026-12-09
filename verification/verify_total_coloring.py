"""Finite certificates for Total coloring with three colors above the chromatic index.

All arithmetic comparisons use integers or rational intervals. Run with Python
3.8 or later. The JSON report beside this file records only mathematical data.
"""

import json
import os
from pathlib import Path
from tempfile import NamedTemporaryFile
from fractions import Fraction as F
from itertools import combinations, permutations, product
from math import ceil, floor


pending_checks = 0
results = []


def check(test, label):
    global pending_checks
    if not test:
        raise AssertionError(label)
    pending_checks += 1


def done(label):
    global pending_checks
    results.append({"group": label, "comparisons": pending_checks})
    pending_checks = 0
    print("PASS " + label)


def exp_neg(x):
    """Consecutive Taylor polynomials bracket exp(-x), also when x > 1."""
    x = F(x)
    term = total = F(1)
    for j in range(1, 27):
        term *= -x / j
        total += term
    return total - term * x / 27, total


def outward(value, upper=False):
    grid = 10**12
    rounded = ceil(value * grid) if upper else floor(value * grid)
    return F(rounded, grid)


Z = F("0.0001")
EPS = Z**2 / 100
GAMMA = F(".01")
C = F("1.001")
PA = 1 - F(".56") * GAMMA
PB = F(".44") * (1 - GAMMA)


def p_interval(x):
    lo, hi = exp_neg(x)
    factor = PA + PB * x
    return outward(lo * factor), outward(hi * factor, True)


def h_interval(x):
    lo, hi = exp_neg(x)
    factor = PA + PB + PB * x
    return outward(PA + PB - hi * factor), outward(PA + PB - lo * factor, True)


def parameters():
    a, t, tau = F(".90"), F(".10"), F(".05")
    # Increasing endpoint ratios bound the full 0 < zeta <= Z interval.
    c0 = (EPS + (EPS / t) ** 2) / (2 * t)
    K = EPS + (2 * a - 1) * c0
    kscale = K / Z**2
    check(kscale == F(".05") + F(".04") * Z**2, "normalized cut coefficient")
    U = max(a + EPS / a, 2 * (t + c0))
    b, kappa = F(".0002"), F("1e-13")
    theta = kappa / b**2
    De = 2 * (t + c0) + F(".00001") + theta
    inv_d = EPS / 1000  # d >= 1000/epsilon_0 and arbitrarily larger
    qd = 1 + inv_d
    r, eta = EPS / 10**8, EPS / 10**11
    DS = 1 / (1 - r)
    sigma = EPS * F(".000022")
    check(2 * a - 1 > tau and 3 * EPS / (2 * tau) < 1 - a and t + tau < F(".5"), "Reed balls")
    check(2 * (t + c0 + EPS / a) < 1 and kscale < F(".050001"), "matching and cut")
    members_z = 2 * (kscale + 1 / (100 * a)) * Z + kscale + 2 * inv_d / Z
    check(members_z < F(".051") and members_z * Z < F("1e-5"), "early members")
    check(De < F(".201") and F(".20") * (1 - theta) > F(".199"), "site degrees")
    check(
        (1 - theta) / 2 - (1 + theta / 2) * F(".20") > F(".299"), "nonedges before rounding"
    )
    done("Reed rows, ordinary dichotomy and early degree")

    saved = F(".298") * exp_neg(16 * GAMMA)[0] * GAMMA**2
    ret_lower = GAMMA * exp_neg(3 * GAMMA)[0]
    for atoms, exponent in ((2, 3), (5, 6)):
        check(atoms * DS / (1 - atoms * GAMMA * DS * inv_d) < exponent, "pilot product bound")
    check(
        saved > F(".25") * GAMMA**2
        and F(".25") * GAMMA**2 - GAMMA * DS * r / EPS > sigma / EPS,
        "pilot surplus",
    )
    check(F(".199") * ret_lower - DS * GAMMA * r / EPS > sigma / EPS, "degree saving")
    check(
        F(".49") / (F("1.01") ** 2) > F(".298") and ret_lower * (1 - DS / F("1.01")) > sigma,
        "prescribed larger seeds",
    )
    check(
        ret_lower * (1 - F("2e-10")) / 2 > F(".004") > F(".000022") / 100,
        "every fixed linear seed surplus",
    )
    check(exp_neg(3 * GAMMA)[0] ** 2 > F(".9417"), "two private thinning factors")
    done("pilot credit at the critical and larger seed sizes")

    log_bound = F(1) + 24 * F("2.31")
    check(exp_neg(F("2.31"))[1] < F(".1") and exp_neg(1)[1] < F(".5"), "log bounds")
    check(Z * log_bound < F(".006") and 4 * F(".006") < F(".05") - Z, "joint cutoff")
    pmin = F(".33")
    # Divide the gap by sigma, using 0 < 1-gamma_ret < 1 and L/m <= 1.
    check(
        pmin - F(".25") - sigma / 4 - (DS - 1) / sigma - F(".01") > F(".05"), "normalization"
    )
    check((pmin - sigma / 4) * (1 - GAMMA) > F(".32"), "frozen list")
    check(
        (DS - 1) / sigma < F(".001") and F(".25") * (1 - GAMMA) > F(".01"),
        "list error allowances",
    )
    check(pmin - F(".25") - sigma / 4 > 0, "head marginal cancellation")
    alpha = eta / 1000
    delta = alpha**2 / 16
    check(1 - (1 + alpha / 4) * (1 - alpha) >= alpha / 2, "interval list floor")
    check(alpha + delta + 3 * delta / alpha < F(".003") * eta, "frozen vacancy budget")
    check(10**8 > 1000 and F(1, 10**8) < F(".001"), "horizon allowances")
    done("frozen lists, color-degrees and head rates")

    FF = F(".925")
    jnorm = (1 - eta / FF) * 2 * U * (FF - U) / kscale
    check(F(".8999") < jnorm and 2 * a * (FF - a) / F(".05") == F(".9"), "board capacity")
    check(
        F("1.02") * F(".05") ** 2 + 3 * F(".05") * Z + 9 * Z**2 < F(".00257"), "all products"
    )
    check(U + F(".018") < FF and (F(3) / F(".59998")) < 7, "main-color column budget")
    check(
        F("1.01") * DS < F("1.02") and 2 * (F("1.01") * DS) ** 2 < 3, "ordinary board charges"
    )
    done("board price and all cross-phase products")

    e_up = 1 / exp_neg(1)[0]
    log_mgf = (1 / exp_neg(F(".5"))[0] - 1) / 2
    threshold = F(".006") - 2 * b
    check(threshold / b == 28, "prefix exponent")
    mu_z = F("1.01") * DS * kscale * F(".05")
    check(e_up * mu_z / threshold < 2 and e_up * mu_z * Z < b, "prefix envelope")
    check(F(".05") / (Z * b) * (2 * Z) ** 28 < eta / 1000, "phase prefix loss")
    pilot_base = e_up * DS * kscale * Z**2 * GAMMA / threshold
    check(
        pilot_base**28 / b < F("1e-100") and pilot_base**28 / b < eta / 1000, "pilot prefix"
    )
    extra_base = e_up * DS * K * GAMMA / (threshold - b)
    check(
        2 * extra_base**27 / b < exp_neg(12 * GAMMA)[0] - exp_neg(16 * GAMMA)[1],
        "two fixed anchors",
    )
    # h >= .049/zeta, and 2^-h/zeta^2 increases up to Z on this interval.
    check(F(1, 2) ** 490 < eta / 1000, "early menu failure")
    check(
        log_mgf < F(1, 3)
        and F(4, 3) * kscale * (GAMMA * DS * Z + DS * F(".05")) + F(1, 4) < F(".5"),
        "sum of incoming compensators",
    )
    done("three prefix budgets, rare erasures and aggregate cut")

    reserve_loss = eta / r + 2 * F(".45") + 50 * eta + 2 * (25 * e_up / 5000) ** 5 / b
    rho = F("1.02") * kappa / 1000
    check(1 - F(1, 25) - reserve_loss > F(".058"), "reserve extension")
    check(U + 10000 * rho + 12 * b < F(".903"), "small reserve column")
    check(2 * (F(".45") - F(".44")) ** 2 == F(1, 5000), "reserve flags")
    check(F("1.01") * 25 * (eta / Z) < F(1, 8), "reserve cut")
    done("reserve flags, extension and block quotas")

    H, R, Q = F("1.001"), F("1.2"), F(25)
    Kp = 7 * EPS
    check(K * qd + 3 * inv_d < Kp and FF + Kp < F(".926"), "Class 1 balance")
    check(H * (1 - F("1e-5") - K / FF) > 1, "board order")
    g = R**2 * Q * EPS * H**2
    base = 1 / (1 - g)
    D = 2 * Kp * base * Q * H * R
    s = R * H**2 * (base**2 + (Q + base) * D)
    S = R * (s * EPS + 2 * H * Q * Kp)
    rows = Z * (H * base + max(H * base, s)) + H * D
    cols = g + H * min(R * F(".926"), F(".926") + S)
    check(
        rows < F(".00023") < 1 - 1 / R and cols < F(".927") < 1 - 1 / Q,
        "permutation resources",
    )
    done("late permutations with column factor 25")

    w_z = kscale * qd**2
    check(
        w_z < F(".051") and (members_z + 2 * kscale * Z + 1) * qd + 4 * inv_d / Z < 2,
        "weak rows and cleaned columns",
    )
    check(2 * a - 1 - 2 * c0 - 2 * Z - 3 * w_z * Z > F(".79"), "star Hall")
    check(1 - c0 - w_z * Z > F(".99") and qd * (1 + EPS / a) < F("1.01"), "core size")
    check((1 - 2 * Z) / F("1.01") > F(".98") and F(".98") * F(".96") > F(1, 5), "walks")
    check(
        1 + w_z + inv_d / Z < 4 * F(".99") and 2 + w_z < 4 * F(".99"),
        "row and column omissions before parity trimming",
    )
    for spare in (2, 3):
        check(1 + (spare + 1) * inv_d < spare * F(".99"), "enough parity slots")
        mult = 1 + 2 * ceil(spare * F("1.01") / 2)
        check(
            mult <= 7 and 32 * Z + 35 * inv_d / F(".99") < 1 and 7 * inv_d / Z < F(".99"),
            "trimming",
        )
    done("Hall peeling, parity and prescribed palettes, including p=2")

    check(1 - r - De - 2 * (t + c0) - F(".59998") > F(".000007"), "zero-send list margin")
    check(
        1 - r - De - 2 * (t + c0) > F(".59998") and De / F(".59998") < F(".4"),
        "early-stage collisions",
    )
    check(
        F(".4") / 10**8 < F(".0004") and 2 / F(10**8) < F(".003"),
        "early collision and ordinary overflow budgets",
    )
    done("zero-send early lists and collision budgets")


def scalar_clock():
    slo, shi = F("1.60124"), F("1.60126")
    binv = F("1e-21") / (10**8 * 500**2)  # uniform upper bound on 1/B
    check(
        h_interval(slo)[1] + 25 * binv < C < h_interval(shi)[0] - 25 * binv,
        "ordinary endpoint including the exact discrete sum",
    )
    check(
        p_interval(shi)[0] - 10 * binv > F(".3411")
        and p_interval(slo)[1] + 10 * binv < F(".3412"),
        "terminal ordinary availability",
    )
    check(
        h_interval(F("1.62"))[0] > C + F(".001")
        and p_interval(F("1.63"))[0] > F(".33") + 10 * binv,
        "bootstrap of exact discrete ordinary clock",
    )
    check(
        C / F(".33") < F("3.04") and F("3.04") ** 2 < 10 and 10 * F("1.63") + 5 < 25,
        "discrete error constants",
    )
    # Independent check of the exact Bernoulli recurrence at a smaller rational horizon.
    zero, one = 1 - GAMMA, GAMMA
    for u in (F(1, 17), F(2, 19), F(1, 11), F(3, 31)):
        zero, one = zero * (1 - u), one * (1 - u) + zero * u
    rates = (GAMMA, F(1, 17), F(2, 19), F(1, 11), F(3, 31))
    law = bernoulli_law(rates)
    check(zero + F(".44") * one == law[0] + F(".44") * law[1], "exact benchmark")
    done("ordinary clock in (1.60124, 1.60126), terminal availability in (.3411, .3412)")


def bernoulli_law(rates):
    law = [F(1)]
    for p in rates:
        extended = [F(0)] * (len(law) + 1)
        for i, mass in enumerate(law):
            extended[i] += mass * (1 - p)
            extended[i + 1] += mass * p
        law = extended
    return law


def ghost_fixture():
    """Enumerate the two occupancy tails, including a strict two-arrival error."""
    double_crossing = False
    for capacity in (1, 2):
        for rate in (F(1, 7), F(1, 4), F(2, 9)):
            raw = [1 - rate / 2, rate / 3, rate / 6]
            hit = 1 - raw[0]
            fill = (rate - hit) / (1 - hit)
            corrected = [raw[0] * (1 - fill), raw[1] + raw[0] * fill, raw[2]]
            check(sum(corrected) == 1 and 1 - corrected[0] == rate, "equalized hit")
            for old in range(capacity + 1):
                for level in range(1, capacity + 1):
                    one_bit = (1 - rate) * int(old >= level) + rate * int(old + 1 >= level)
                    actual = sum(
                        mass
                        for k, mass in enumerate(corrected)
                        if min(capacity, old + k) >= level
                    )
                    check(one_bit <= actual <= one_bit + raw[2], "two-sided tail bound")
                    double_crossing |= actual > one_bit
    check(double_crossing, "strict crossing from below the preceding level")
    done("two-sided occupancy at capacities one and two, including a double arrival")


def pilot_fixture():
    # A three-leaf star, four main names. Output polynomials have rational
    # coefficients in x=exp(-3 gamma). The fair private coins use x/P.
    n = 4
    sites = tuple(range(4))
    nb = [{1, 2, 3}, {0}, {0}, {0}]
    heads = {(0, i - 1): i for i in (1, 2, 3)}
    heads.update({(i, i - 1): 0 for i in (1, 2, 3)})
    entries = list(product(sites, range(n)))
    p = GAMMA / n
    P = {}
    for u, c in entries:
        escape = F(1)
        for v in sites:
            if u == v:
                continue
            banned = {c} if v in nb[u] else set()
            if (u, c) in heads:
                banned.update(h for h in range(n) if heads.get((v, h)) == heads[u, c])
            escape *= 1 - len(banned) * p
        P[u, c] = escape

    # Polynomial utilities for the few private coins in one fixture.
    def mul(a, b):
        out = [F(0)] * (len(a) + len(b) - 1)
        for i, x in enumerate(a):
            for j, y in enumerate(b):
                out[i + j] += x * y
        return out

    acc = {}

    def add(name, coeff, mass):
        target = acc.setdefault(name, [F(0)] * 6)
        for j, x in enumerate(coeff):
            target[j] += x * mass

    for raw in product(range(-1, n), repeat=4):
        count = sum(c >= 0 for c in raw)
        mass = p**count * (1 - GAMMA) ** (4 - count)
        escaped = {}
        for u, c in enumerate(raw):
            if c < 0 or any(raw[v] == c for v in nb[u]):
                continue
            dest = heads.get((u, c))
            if dest is not None and any(
                v != u and heads.get((v, h)) == dest for v, h in enumerate(raw)
            ):
                continue
            escaped[u] = 1 / P[u, c]
            add((u, c), [0, escaped[u]], mass)
        bidders = [v for v in escaped if heads.get((v, raw[v])) == 0]
        check(len(bidders) <= 1, "pilot cap")
        for event, tested in (("name", [v for v in nb[0] if raw[v] == 0]), ("rem", [1])):
            avoid = [F(1)]
            for v in tested:
                if v in escaped:
                    avoid = mul(avoid, [1, -escaped[v]])
            add(event, avoid, mass)
            if bidders and bidders[0] not in tested:
                add("joint_" + event, mul(avoid, [0, escaped[bidders[0]]]), mass)
        witnesses = [
            (u, v)
            for u, v in combinations(nb[0], 2)
            if raw[u] == raw[v] == 0 and all(raw[z] != 0 for z in nb[0] - {u, v})
        ]
        check(len(witnesses) <= 1, "fixed-name disjointness")
        for u, v in witnesses:
            if u in escaped and v in escaped:
                add("save", [0, 0, escaped[u] * escaped[v]], mass)
    for entry in entries:
        check(acc[entry] == [0, p, 0, 0, 0, 0], "polynomial retention identity")
    xl, xh = exp_neg(3 * GAMMA)
    check(min(P.values()) > xh, "valid equalization on fixture")

    def evaluate(coeff):
        lo = sum(a * (xl if a >= 0 else xh) ** i for i, a in enumerate(coeff))
        hi = sum(a * (xh if a >= 0 else xl) ** i for i, a in enumerate(coeff))
        return lo, hi

    check(evaluate(acc["save"])[0] >= 3 * p**2 * exp_neg(16 * GAMMA)[1], "saving on star")
    hit_lo, hit_hi = 3 * p * xl, 3 * p * xh
    ghost_lo, ghost_hi = (GAMMA - hit_hi) / (1 - hit_hi), (GAMMA - hit_lo) / (1 - hit_lo)
    for event in ("name", "rem"):
        low, high = evaluate(acc[event])
        joint_low, joint_high = evaluate(acc["joint_" + event])
        # g+(1-g)Pr(real hit|event) is increasing in both arguments.
        condlo = ghost_lo + (1 - ghost_lo) * joint_low / high
        condhi = ghost_hi + (1 - ghost_hi) * joint_high / low
        check(
            GAMMA - F(".003") < condlo <= condhi < GAMMA + F(".003"),
            "finite conditional error",
        )
    done(
        "pilot star: exact retention polynomials, disjoint savings and both conditional errors < .003"
    )


def early_menu_fixture():
    names = tuple(range(5))
    menus = list(permutations(names, 2))
    for size in range(1, len(names) + 1):
        for allowed in combinations(names, size):
            mass = dict.fromkeys(allowed, F(0))
            misses = 0
            for menu in menus:
                first = next((name for name in menu if name in allowed), None)
                if first is None:
                    misses += 1
                    for name in allowed:
                        mass[name] += F(1, len(menus) * size)
                else:
                    mass[first] += F(1, len(menus))
            check(
                all(value == F(1, size) for value in mass.values()), "hidden-menu uniformity"
            )
            check(F(misses, len(menus)) <= (1 - F(size, len(names))) ** 2, "fallback bound")

    # One shared column, three chronological batches, sorted once by weight.
    # The tiny contributions are charged to their reserved mass.
    b = F(".0002")
    limit = F(".006")
    weights = [b] * 32 + [b / 2] * 4
    tiny = [b / 10] * 8
    ordered = sorted(range(len(weights)), key=lambda i: (weights[i], i))
    prefix = F(0)
    keep = set()
    for site in ordered:
        prefix += weights[site]
        if prefix <= limit - b:
            keep.add(site)
    check(0 < len(keep) < len(weights) and sum(tiny) <= b, "nontrivial prospective marks")
    for order in permutations(range(3)):
        committed = sum(tiny)
        for stage in order:
            committed += sum(weights[i] for i in keep if i % 3 == stage)
            check(committed <= limit, "all chronological prefixes")
    check(sum(tiny) + sum(weights) > limit, "uncapped combined column")
    done("early menus: exact rejection law and one prefix across three stages")


def twin_fixture():
    """A single proposal on one shore deletes a fixed name at every twin."""
    for degree in (2, 8, 32):
        left = range(degree)
        right = range(degree, 2 * degree)
        available = {v: {0, 1} for v in right}
        before = sum(0 in available[v] for v in right)
        neighbors = {u: tuple(right) for u in left}
        for v in neighbors[0]:
            available[v].discard(0)
        after = sum(0 in available[v] for v in right)
        check(before - after == degree, "pointwise color-degree jump")
    done("a fixed color loses an entire shore of twins")


def class_one_fixture():
    # Triangle with a pendant edge. Two doublings fill all degree deficits.
    edges = {(0, 1): 1, (1, 2): 2, (0, 2): 3, (0, 3): 2}
    order = 4
    initial_triangles = [1, 1, 1, 0]
    for iteration in range(3):
        incident = [set() for _ in range(order)]
        neighbors = [set() for _ in range(order)]
        for (x, y), name in edges.items():
            check(
                x < y and name not in incident[x] and name not in incident[y],
                "proper simple seed",
            )
            for v, w in ((x, y), (y, x)):
                incident[v].add(name)
                neighbors[v].add(w)
        for v, group in enumerate(neighbors):
            triangles = sum(y in neighbors[x] for x, y in combinations(group, 2))
            check(triangles == initial_triangles[v % 4], "regularization neighborhood")
        if all(len(row) == 3 for row in incident):
            break
        doubled = dict(edges)
        doubled.update({(x + order, y + order): name for (x, y), name in edges.items()})
        for v, row in enumerate(incident):
            missing = {1, 2, 3} - row
            if missing:
                doubled[v, v + order] = min(missing)
        edges, order = doubled, 2 * order
    check(
        iteration == 2 and all(len(row) == 3 for row in incident), "regular Class 1 extension"
    )
    # A sink of degree two, a branching child, and a triangle with a leaf.
    f = [4, 1, 2, 2, 3, 3, 1, 2, 3, 2]
    directed = [(1, 0), (2, 0), (3, 1), (4, 1), (5, 2), (6, 7), (7, 8), (8, 6), (9, 6)]
    old = [set() for _ in f]
    used = [set() for _ in f]
    recolored = [5, 6, 4, 6, 4, 4, 5, 6, 5]
    for (x, y), color in zip(directed, recolored):
        check(f[x] != f[y] and f[x] in (1, 2, 3), "conflict orientation")
        check(f[x] not in old[x] | old[y], "proper fixture seed")
        check(color not in used[x] | used[y] | {f[x], f[y]}, "cleaned edge")
        for v in (x, y):
            old[v].add(f[x])
            used[v].add(color)
    check(used[0] == {5, 6} and any(4 in row for row in used), "spare color away from sink")
    done("Class 1 doubling and conflict recoloring on a tree and an odd unicycle")


if __name__ == "__main__":
    parameters()
    scalar_clock()
    pilot_fixture()
    ghost_fixture()
    early_menu_fixture()
    twin_fixture()
    class_one_fixture()
    comparisons = sum(group["comparisons"] for group in results)
    report = {
        "status": "PASS",
        "groups": results,
        "comparisons": comparisons,
        "ordinary_clock": ["1.60124", "1.60126"],
        "terminal_nonfull_fraction": [".3411", ".3412"],
        "early_list_lower_bound": ".59998",
        "pilot_star_raw_states": 5**4,
        "early_ordered_menus": 20,
        "early_nonempty_lists": 31,
        "parity_spares": [2, 3],
    }
    target = Path(__file__).resolve().with_name("summary.json")
    temporary = None
    try:
        with NamedTemporaryFile(
            mode="w",
            encoding="ascii",
            newline="\n",
            dir=target.parent,
            prefix=".summary-",
            delete=False,
        ) as stream:
            temporary = Path(stream.name)
            json.dump(report, stream, indent=2, ensure_ascii=True, sort_keys=True)
            stream.write("\n")
        temporary.chmod(0o644)
        os.replace(temporary, target)
    finally:
        if temporary is not None:
            temporary.unlink(missing_ok=True)
    print("PASS all {} groups ({} comparisons)".format(len(results), comparisons))
