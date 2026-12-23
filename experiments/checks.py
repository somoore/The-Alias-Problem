"""Finite checks for The Alias Problem. Run with Python 3.10+ (standard library)."""

from collections import Counter
from fractions import Fraction as F
from itertools import combinations, combinations_with_replacement, product
from typing import NamedTuple


def require(test, *context):
    if not test:
        raise AssertionError(context)


def sums(values):
    """Entry m is the sum on mask m. Equal values have distinct positions."""
    out = [0]
    for value in values:
        out += [s + value for s in out]
    return out


class Problem(NamedTuple):
    fixed: F
    nominal: tuple
    deviation: tuple
    size: int
    threshold: F
    coupled_fixed: F


def anchor(v, q, b):
    w = sum(v) + 1
    big = w * (b + 1)
    gamma = F(w + b - 1, big)
    d = tuple(gamma * big / x for x in (*v, w))
    c = tuple(gamma * (big + x) - delta for x, delta in zip(v, d)) + (F(0),)
    t = gamma * (q * big + b)
    return Problem(t + gamma, c, d, q + 1, t, F(0))


def dyadic(v, p, b):
    w = 1 << sum(v).bit_length()
    u = w << len(v)
    a = 8 * (1 << (p - 1).bit_length()) * w * u
    h = tuple(F(2 * b - 1 - 2 * p * x, 2 * a) for x in v)
    d = tuple(p + delta for delta in h)
    c = tuple(1 + F(x, u) - delta for x, delta in zip(v, h))
    t = p * p + F(2 * b + 1, 2 * u)
    return Problem(F(p + 1), c, d, p, t, F(p + 1))


def check_normalized():
    """Anchor with fixed choices eliminated. Include targets beyond the total."""
    cases = yes = tested = 0
    for n in range(1, 6):
        for v in combinations_with_replacement((1, 2, 3, 5, 11), n):
            for b in range(1, sum(v) + 3):
                # Only the size and threshold depend on q at this stage.
                model = anchor(v, 1, b)
                gain = sums(model.deviation)
                base = sums(model.nominal)
                weight = sums(1 / d for d in model.deviation)
                masks = range(1 << (n + 1))
                hits = [a for a in masks if weight[a] <= 1]
                cost = [base[y] + max(gain[a] for a in hits if a & y == a)
                        for y in masks]
                tested += len(masks) * len(hits)
                for q in range(1, n + 1):
                    limit = anchor(v, q, b).threshold
                    best = min(cost[y] for y in masks if y.bit_count() == q + 1)
                    expected = any(sum(s) == b for s in combinations(v, q))
                    require((best <= limit) == expected, v, q, b, best, limit)
                    cases += 1
                    yes += expected
    require(cases == 22560, cases)
    print(f"Normalized anchor: {cases} cases, {yes} yes, {tested} containment tests")


def selection_inputs():
    for n in range(1, 5):
        for v in combinations_with_replacement((1, 2, 4, 7), n):
            for q in range(1, n + 1):
                for b in range(1, sum(v) + 1):
                    yield v, q, b
    # Include neighbouring targets that coincide under binary64 rounding.
    h = 1 << 137
    v = (h + 1, 1, h, 2, 3)
    for q in range(1, len(v) + 1):
        for b in (1, h - 1, h, h + 1, 2 * h + 1, sum(v)):
            yield v, q, b


def check_plans(build, v, q, b, count):
    """Enumerate both vectors and every support. Charge only the hits in y."""
    fixed, c, d, p, t, coupled = build(v, q, b)
    ctx = (build.__name__, v, q, b)
    require(min(c) >= 0 and min(d) > 0, ctx, c, d)
    weights = sums(1 / delta for delta in d)
    base, gain, source = sums(c), sums(d), sums(v)
    masks = range(1 << len(d))
    hits = [a for a in masks if weights[a] <= 1]
    if build is dyadic:
        eps = F(1, 1 << len(v))
        for i, j in zip(c, d):
            require(abs(i - 1) < eps and abs(j - p) < eps, ctx, i, j)
            require(0 < i < fixed < i + j, ctx, i, j)
        for z in (*c, *d, t):
            require(z.denominator.bit_count() == 1, ctx, z)
        for a in masks:
            size = a.bit_count()
            fits = size < p or (size == p and source[a] < b)
            require((weights[a] <= 1) == fits, ctx, a, weights[a])

    single_yes = False
    coupled_yes = [False] * (p + 1)
    for y in masks:
        ny = y.bit_count()
        if ny > p:
            continue
        cost = base[y] + max(gain[a & y] for a in hits)
        chosen = y & ((1 << len(v)) - 1)
        expected = ny == p and chosen.bit_count() == q and source[chosen] == b
        for x in masks:
            nx = x.bit_count()
            if nx + ny == p and x & y == 0:
                accept = cost + nx * fixed <= t
                require(accept == expected, ctx, "single", x, y, cost, t)
                count["single plans"] += 1
                single_yes |= accept
            if nx == ny == p:
                accept = cost + nx * coupled <= t + p * coupled
                for k in range(p - (x & y).bit_count(), p + 1):
                    require(accept == expected, ctx, "coupled", x, y, k, cost, t)
                    count["coupled plans including k"] += 1
                    coupled_yes[k] |= accept

    target = any(sum(s) == b for s in combinations(v, q))
    require(single_yes == target and all(ans == target for ans in coupled_yes), ctx)
    count["cases"] += 1
    count["yes"] += target
    count["supports"] += len(masks)
    count["exact budget ties"] += weights.count(1)


def check_selection():
    check_normalized()
    for build in (anchor, dyadic):
        totals = Counter()
        for v, q, b in selection_inputs():
            check_plans(build, v, q, b, totals)
        require(totals["cases"] == 2774, build.__name__, totals)
        print(build.__name__, dict(totals))


def sweep(items, p, a, *, witness=False):
    """Exact score for (fixed, nominal, degraded) triples, optionally with plan and swaps."""
    from heapq import heapify, heappop, heappush
    from itertools import groupby

    n = len(items)
    if not 0 <= p <= n or a < 0 or any(s < 0 or not 0 <= g <= f for s, f, g in items):
        raise ValueError("Expected 0 <= p <= n, a >= 0, s >= 0 and 0 <= g <= f")
    base = [max(s, g) for s, f, g in items]
    chosen = [False] * n
    rising = [False] * n
    flats, rises, events = [], [], []
    for i in sorted(range(n), key=base.__getitem__, reverse=True)[:p]:
        chosen[i] = True
        flats.append((base[i], i))
    heapify(flats)
    total = best = sum(v for v, i in flats)
    rate = best_time = 0
    entrants = []
    for i, (_, f, g) in enumerate(items):
        if base[i] < f:
            events.extend([(base[i] - g, i, True), (f - g, i, False)])

    for t, changes in groupby(sorted(events), key=lambda event: event[0]):
        # Validate stale keys, including flats that have already finished rising.
        while True:
            while flats:
                v, i = flats[0]
                if chosen[i] and not rising[i] and v == base[i]:
                    break
                heappop(flats)
            while rises:
                neg, j = rises[0]
                if not chosen[j] and rising[j]:
                    break
                heappop(rises)
            if not flats or not rises or t - neg <= v:
                break
            heappop(flats)
            heappop(rises)
            chosen[i], chosen[j] = False, True
            entrants.append(j)
            total += -neg - v
            rate += 1

        # Grouped slope changes preserve every score at this endpoint.
        for _, i, start in changes:
            _, f, g = items[i]
            x = g if start else f
            if chosen[i]:
                total += x - base[i]
                rate += 1 if start else -1
                if not start:
                    heappush(flats, (x, i))
            elif start:
                heappush(rises, (-x, i))
            rising[i], base[i] = start, x
        candidate = total + (rate - a) * t
        if candidate > best:
            best, best_time = candidate, t
    if not witness:
        return best

    # Reconstruct once, avoiding a copy of the selected set at every improvement.
    uncertain = [min(f, g + best_time) for _, f, g in items]
    order = sorted(range(n), key=lambda i: max(items[i][0], uncertain[i]), reverse=True)
    plan = [(i, uncertain[i] > items[i][0]) for i in order[:p]]
    return best, plan, entrants


class UnitPlan(NamedTuple):
    x: tuple
    y: tuple
    delta: tuple
    cost: F


def unit_plan(fixed, nominal, deviation, p, budget):
    """Return both masks, an attaining attack and the optimum for unit charges."""
    n = len(fixed)
    if not (len(nominal) == len(deviation) == n and isinstance(p, int) and 0 <= p <= n):
        raise ValueError("Invalid vector lengths or selection size")
    for row in (fixed, nominal, deviation, (budget,)):
        if any(not isinstance(x, (int, F)) or x < 0 for x in row):
            raise ValueError("Use nonnegative integers or fractions")
    a = min(n, budget // 1)
    h = max((max(f, c + d) for f, c, d in zip(fixed, nominal, deviation)), default=0)
    scores = [(h - f, h - c, h - c - d) for f, c, d in zip(fixed, nominal, deviation)]
    value, plan, _ = sweep(scores, p, a, witness=True)
    x, y, delta = [0] * n, [0] * n, [0] * n
    for i, uncertain in plan:
        (y if uncertain else x)[i] = 1
    exposed = (i for i in range(n) if y[i])
    for i in sorted(exposed, key=deviation.__getitem__, reverse=True)[:a]:
        delta[i] = deviation[i]
    return UnitPlan(tuple(x), tuple(y), tuple(delta), F(p * h - value))


def sweep_checks():
    """Enumerate plans and all subsets of affected rich readings independently."""
    from random import Random

    def instances():
        scores = [(s, f, g) for s in range(3) for f in range(3) for g in range(f + 1)]
        for n in range(4):
            yield from combinations_with_replacement(scores, n)
        rng = Random(97)
        for _ in range(100):
            yield tuple((rng.randrange(100), f, rng.randrange(f + 1))
                        for f in (rng.randrange(100) for _ in range(5)))

    cases = 0
    for items in instances():
        n = len(items)
        best = [[0] * (n + 2) for _ in range(n + 1)]
        for plan in product((0, 1, 2), repeat=n):
            p = n - plan.count(0)
            rich = [i for i, m in enumerate(plan) if m == 2]
            nominal = sum(items[i][m - 1] for i, m in enumerate(plan) if m)
            worst = nominal
            for a in range(n + 2):
                for affected in combinations(rich, a):
                    worst = min(worst, nominal - sum(items[i][1] - items[i][2] for i in affected))
                best[p][a] = max(best[p][a], worst)
        for p, values in enumerate(best):
            for a, expected in enumerate(values):
                actual = sweep(items, p, a)
                if actual != expected:
                    raise AssertionError((items, p, a, expected, actual))
                cases += 1
    require(cases == 29162, cases)
    print(f"Fixed-size sweep matched exhaustive selection on {cases:,} cases.")


def replay_checks():
    """Compare the context formula with binary decision trees that must return a witness."""
    from functools import cache

    cases = 0
    for costs in ((1, 1), (1, 2), (1, 2, 1)):
        masks = range(1 << len(costs))
        price = [sum(c for i, c in enumerate(costs) if z & (1 << i)) for z in masks]
        if len(costs) == 2:
            plans = ((xs, b) for k in range(1, 5) for xs in combinations(masks, k)
                     for b in range(sum(costs) + 1))
        else:
            plans = [((1, 2), 4), ((0, 1, 5), 2), ((1, 2, 4), 4), ((3, 5, 6), 1)]
        for starts, budget in plans:
            edges = sorted((price[z], a | z, b | z) for a, b in combinations(starts, 2)
                           for z in masks if price[z] <= budget and (a | z) != (b | z))

            @cache
            def minimax(row):
                # -1 is unknown. Stop only when all completions agree on a
                # cheapest witnessed edge or when no edge can disagree.
                first = None
                for p, a, b in edges:
                    if first is not None and p > first:
                        break
                    if row[a] == -1 or row[b] == -1:
                        first = p
                    elif row[a] != row[b]:
                        return 0
                if first is None:
                    return 0
                return 1 + min(max(minimax(row[:i] + (v,) + row[i + 1:]) for v in (0, 1))
                               for i in masks if row[i] == -1)

            union = 0
            for a in starts:
                union |= a
            access = {v: min((price[v ^ a] for a in starts if (v & a) == a),
                             default=budget + 1) for v in masks}
            eligible = [v for v in masks if access[v] <= budget]
            pairs = [(a, b) for a, b in combinations(eligible, 2) if (a ^ b) & ~union == 0]
            for row in product((-1, 0, 1), repeat=len(masks)):
                cutoff = min((max(access[a], access[b]) for a, b in pairs
                              if row[a] >= 0 and row[b] >= 0 and row[a] != row[b]),
                             default=budget + 1)
                predicted = 0 if len(starts) == 1 else sum(
                    row[v] == -1 and access[v] < cutoff for v in eligible)
                actual = minimax(row)
                if predicted != actual:
                    raise AssertionError((costs, starts, budget, row, predicted, actual))
                cases += 1
            minimax.cache_clear()
    require(cases == 34749, cases)
    print(f"Replay minimax matched on {cases:,} partial transcripts.")


if __name__ == "__main__":
    check_selection()
    sweep_checks()
    replay_checks()
