"""Independent tests of the proposed selection results. Python 3.10+, exact arithmetic."""
from fractions import Fraction as F
from itertools import combinations_with_replacement, product
from random import Random

from checks import anchor, dyadic, require, sweep


def totals(values):
    result = [0]
    for i, value in enumerate(values):
        result.extend(result[j] + value for j in range(1 << i))
    return result


def decide(problem, *, strict=False, volume=False):
    """Enumerate every support, then propagate maxima over subsets of each y.

    On these constructed instances all fixed costs within a family are equal.
    For any y of size at most p, disjoint fixed choices fill the single plan.
    For size p in the coupled case x=y realizes every permitted overlap bound.
    """
    fixed, c, d, p, threshold, coupled = problem
    base = totals(c)
    gains = totals(d)
    charges = totals([1 if volume else 1 / delta for delta in d])
    loss = [g if (w < 1 if strict else w <= 1) else 0 for w, g in zip(charges, gains)]
    for i in range(len(d)):
        bit = 1 << i
        for y in range(len(loss)):
            if y & bit:
                loss[y] = max(loss[y], loss[y ^ bit])
    single = pair = False
    for y, worst in enumerate(loss):
        m = y.bit_count()
        if m <= p:
            single |= base[y] + worst + (p - m) * fixed <= threshold
        if m == p:
            pair |= base[y] + worst + p * coupled <= threshold + p * coupled
    return single, pair


def check_padding():
    # Start before the padding reduction. The oracle only sees the raw subset sums.
    count = 0
    for m in range(1, 5):
        for raw in combinations_with_replacement(range(5), m):
            possible = set(totals(raw))
            for b in range(sum(raw) + 2):
                expected = b in possible
                # Fixed yes/no templates for immediate cases, including all zeros.
                xs, target = ((2,), 2 if expected else 1) if b == 0 or b > sum(raw) else (raw, b)
                q = len(xs)
                padded = tuple(i + 1 for i in xs) + (1,) * q
                for build in (anchor, dyadic):
                    model = build(padded, q, target + q)
                    require(decide(model) == (expected, expected), raw, b, build.__name__)
                count += 1
    return count


def check_prefix():
    # Endpoints, half activations and ties. The continuous step still needs proof.
    count = 0
    for n in range(1, 5):
        for d in combinations_with_replacement(map(F, ('1/2', '1', '3/2', '2', '3', '5')), n):
            outcomes = [(sum(1 / x for x, j in zip(d, z) if j),
                         sum(x * j / 2 for x, j in zip(d, z))) for z in product(range(3), repeat=n)]
            budgets = sorted({w for w, _ in outcomes})
            for limit in budgets[1:] + [(x + y) / 2 for x, y in zip(budgets, budgets[1:])]:
                cost = gain = 0
                for delta in reversed(d):
                    if cost + 1 / delta > limit:
                        break
                    cost += 1 / delta
                    gain += delta
                require(gain == max(v for w, v in outcomes if w <= limit), d, limit)
                count += 1
    return count


def dp(items, p, a):
    """Sort by loss. Only the first a selected uncertain items pay it."""
    table = {(0, 0): 0}
    for s, f, g in sorted(items, key=lambda x: x[2] - x[1]):
        new = table.copy()
        for (chosen, hits), score in table.items():
            if chosen == p:
                continue
            for key, value in ((hits, s), (min(a, hits + 1), g if hits < a else f)):
                state = chosen + 1, key
                new[state] = max(score + value, new.get(state, -1))
        table = new
    return max(v for (size, _), v in table.items() if size == p)


def check_sweep():
    rng = Random(14291)
    count = 0
    for trial in range(2000):
        n = rng.randint(1, 30)
        p, a = rng.randrange(n + 1), rng.randrange(n + 3)
        bound = (4, 100, 1 << 96)[trial % 3]
        items = [(rng.randrange(bound), f, rng.randint(0, f))
                 for f in (rng.randrange(bound) for _ in range(n))]
        expected = dp(items, p, a)
        for order in (items, items[::-1]):
            value, plan, swaps = sweep(order, p, a, witness=True)
            require(len(plan) == len({i for i, _ in plan}) == p, plan)
            require(len(set(swaps)) == len(swaps) <= n, swaps)
            losses = sorted((order[i][1] - order[i][2] for i, risk in plan if risk), reverse=True)
            realized = sum(order[i][int(risk)] for i, risk in plan) - sum(losses[:a])
            require(expected == value == realized, order, p, a, plan, expected, value, realized)
            count += 1
    for n in range(2, 101):
        m = n * (n - 1)
        items = [(m + (i == n), m + 2 * i, m + (i == n) - i * (i - 1))
                 for i in range(1, n + 1)]
        _, _, entrants = sweep(items, 1, 1, witness=True)
        require(entrants == list(range(n)), n, entrants)
    return count


def check_mutants():
    # SUBSET SUM (2,2), target 1. Both nearby changes must flip this no-instance.
    problem = anchor((3, 3, 1, 1), 2, 3)
    require(decide(problem) == (False, False), problem)
    for rule in (dict(strict=True), dict(volume=True)):
        require(decide(problem, **rule) == (True, True), rule)
    # SUBSET SUM (2^60), target 2^60. Rounding only d to 1 flips the decision.
    h = 1 << 60
    near = dyadic((h + 1, 1), 1, h + 1)
    require(decide(near) == (True, True), near)
    rounded = near._replace(deviation=(F(1), F(1)))
    require(decide(rounded) == (False, False), rounded)


if __name__ == "__main__":
    check_mutants()
    print(f"Selection audit: {check_padding():,} raw inputs per construction, "
          f"{check_prefix():,} prefix tests, {check_sweep():,} DP comparisons, "
          "99 tight swap examples and 3 expected decision reversals.")
