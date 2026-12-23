"""Independent finite oracles for selection and replay. Run from the repository root."""
from functools import cache
from itertools import combinations, product
from random import Random

from checks import F, anchor, dyadic, require, sweep, unit_plan


def subsets(items):
    return (part for r in range(len(items) + 1) for part in combinations(items, r))


def check_sweep(rng, trials):
    # Work in costs, enumerating both the items and their modes.
    for _ in range(trials):
        n = rng.randrange(1, 8)
        p, a = rng.randrange(n + 1), rng.randrange(n + 2)
        fixed, c, d = ([F(rng.randrange(8), rng.randrange(1, 5)) for _ in range(n)]
                       for _ in range(3))
        h = max(fixed + [x + y for x, y in zip(c, d)])
        scores = [(h - x, h - y, h - y - z) for x, y, z in zip(fixed, c, d)]
        expected = min(
            sum(c[i] if i in y else fixed[i] for i in chosen)
            + sum(sorted((d[i] for i in y), reverse=True)[:a])
            for chosen in combinations(range(n), p) for y in subsets(chosen)
        )
        require(p * h - sweep(scores, p, a) == expected, fixed, c, d, p, a)


def check_triples():
    """Enumerate every plan and every affordable attack on the returned plan."""
    rng = Random(47463)
    pool = (F(0), F(1), F(1, 3), F(1, 2**61), F(2**65, 3), F(2**65 + 1, 3),
            F(5, 7), F(2, 7), F(7))
    require(unit_plan([], [], [], 0, 0).cost == 0)
    # A constant score has two redundant formal endpoints and no Python events.
    require(unit_plan([0], [1], [1], 1, 1).cost == 0)
    count = 0
    for trial in range(700):
        n = rng.randrange(1, 8)
        p = rng.randrange(n + 1)
        a = rng.choice((0, 1, p, n + 2, rng.randrange(n + 1)))
        budget = a + F(trial % 3, 3)
        fixed, c, d = [[rng.choice(pool) for _ in range(n)] for _ in range(3)]
        best = min(sum(c[i] if i in y else fixed[i] for i in chosen)
                   + sum(sorted((d[i] for i in y), reverse=True)[:a])
                   for chosen in combinations(range(n), p) for y in subsets(chosen))
        for order in (range(n), range(n - 1, -1, -1)):
            f, g, dev = ([row[i] for i in order] for row in (fixed, c, d))
            x, y, delta, value = unit_plan(f, g, dev, p, budget)
            require(len(x) == len(y) == len(delta) == n, trial)
            require(all((u, v) in ((0, 0), (1, 0), (0, 1)) for u, v in zip(x, y)), trial)
            require(sum(x) + sum(y) == p and sum(z > 0 for z in delta) <= budget, trial)
            require(all(z in (0, v) for z, v in zip(delta, dev)), trial)
            base = sum(u * r + v * s for u, v, r, s in zip(x, y, f, g))
            realized = base + sum(z * v for z, v in zip(delta, y))
            worst = base + max(sum(dev[i] * y[i] for i in attack)
                               for attack in subsets(range(n)) if len(attack) <= budget)
            require(best == value == realized == worst, trial, order, x, y, delta, value)
            count += 1
    require(count == 1400, count)
    return count


def check_boundary(rng, trials):
    # Test equality and adjacent targets, with fixed choices already eliminated.
    for _ in range(trials):
        n = rng.randrange(2, 9)
        values = [rng.randrange(1, 1000) for _ in range(n)]
        q = rng.randrange(1, n + 1)
        target = max(1, sum(rng.sample(values, q)) + rng.choice([-1, 0, 1]))
        for build in (anchor, dyadic):
            _, c, d, p, threshold, _ = build(values, q, target)
            for y in combinations(range(len(c)), p):
                loss = max(sum(d[i] for i in z) for z in subsets(y)
                           if sum(1 / d[i] for i in z) <= 1)
                accepts = sum(c[i] for i in y) + loss <= threshold
                exact = sum(values[i] for i in y if i < n) == target
                require(accepts == (exact and (build is dyadic or n in y)),
                        build.__name__, values, q, target, y)


def check_replay(starts, prices, budget):
    def cost(mask):
        return sum(x for i, x in enumerate(prices) if mask >> i & 1)

    actions = [z for z in range(1 << len(prices)) if cost(z) <= budget]
    masks = sorted({s | z for z in actions for s in starts})
    edges = [(cost(z), masks.index(a | z), masks.index(b | z))
             for z in actions for a, b in combinations(starts, 2) if (a | z) != (b | z)]

    @cache
    def solve(row):
        # Intersect valid outputs over completions. An output reports the
        # minimum price, the two final masks and their labels, or no conflict.
        unknown = [i for i, x in enumerate(row) if x < 0]
        if not unknown:
            hits = [(c, i, j, row[i], row[j]) for c, i, j in edges if row[i] != row[j]]
            if not hits:
                return frozenset([None]), 0
            first = min(hits)[0]
            return frozenset(w for w in hits if w[0] == first), 0
        best = len(row)
        for i in unknown:
            children = [solve(row[:i] + (y,) + row[i + 1:]) for y in range(3)]
            common = frozenset.intersection(*(s for s, _ in children))
            if common:
                return common, 0
            best = min(best, 1 + max(depth for _, depth in children))
        return frozenset(), best

    union = 0
    for start in starts:
        union |= start
    price = [min(cost(z) for z in actions for s in starts if (z | s) == m) for m in masks]
    pairs = [(i, j) for i, j in combinations(range(len(masks)), 2)
             if (masks[i] ^ masks[j]) & ~union == 0]
    for row in product(range(-1, 3), repeat=len(masks)):
        cutoff = min((max(price[i], price[j]) for i, j in pairs
                      if min(row[i], row[j]) >= 0 and row[i] != row[j]), default=budget + 1)
        need = sum(x < 0 and c < cutoff for x, c in zip(row, price))
        require(solve(row)[1] == need, starts, prices, budget, row)
    solve.cache_clear()
    return 4 ** len(masks)


if __name__ == '__main__':
    rng = Random(2312)
    check_sweep(rng, 240)
    print(f"Full unit-charge solutions · {check_triples():,} exact rational trials")
    check_boundary(rng, 180)
    cases = [((1, 2), (1, 1, 1), 2), ((1, 3), (1, 2, 3), 5),
             ((1, 2, 4), (1, 2, 2), 2), ((0, 3, 2), (1, 1), 1)]
    count = sum(check_replay(*case) for case in cases)
    require(count == 8704, count)
    print(f"Cross-checks passed for 240 rational sweeps, 180 inputs per reduction and {count:,} ternary transcripts.")
