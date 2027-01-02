# Copyright (c) 2027 Arist Kojevnikov. All rights reserved.
# Released under Apache 2.0 as described in the file LICENSE.
"""Finite checks for the matrix corollary in the superlinear MCSP paper.

Python 3.10+ with assertions. Toy layouts and the exact large-parameter
inequalities are separate tests. Neither proves a circuit lower bound.
"""
from fractions import Fraction
from random import Random


def log2_exact(n):
    assert n > 0 and n & (n - 1) == 0
    return n.bit_length() - 1


def pair_code(i, bits):
    return sum(1 << (2 * j + ((i >> j) & 1)) for j in range(bits))


def balance(word, w, d):
    """Use the same deterministic, endpoint-only descent as in the proof."""
    assert 0 < w < d and w % 2 == 0 and 0 <= word < 1 << w
    tree = [0] * (2 * d)
    for i in range(w):
        tree[d + i] = 2 * (word >> i & 1) - 1
    for i in range(d - 1, 0, -1):
        tree[i] = tree[2 * i] + tree[2 * i + 1]
    goal = tree[1] // 2
    length = 0
    if goal:
        i = 1
        while i < d:
            i *= 2
            left = tree[i]
            if not min(0, left) <= goal <= max(0, left):
                i += 1
                goal -= left
            assert goal and min(0, tree[i]) <= goal <= max(0, tree[i])
        length = i - d + 1
        assert 0 < length < w and goal == tree[i]
        # A nonzero goal is half the total, so it is attained before the end.
        assert 2 * (word & ((1 << length) - 1)).bit_count() - length == tree[1] // 2
    payload = word ^ ((1 << length) - 1)
    assert payload.bit_count() == w // 2
    return payload | (pair_code(length, log2_exact(d)) << w)


def unbalance(code, w, d):
    suffix = code >> w
    length = sum((suffix >> (2 * i + 1) & 1) << i for i in range(log2_exact(d)))
    assert length <= w and pair_code(length, log2_exact(d)) == suffix
    return (code & ((1 << w) - 1)) ^ ((1 << length) - 1)


def spread(row, d):
    """Leave columns 0 and d/2 empty in ordinary rows."""
    low = (1 << (d // 2 - 1)) - 1
    return ((row & low) << 1) | ((row & ~low) << 2)


def gather(row, d):
    low = (1 << (d // 2 - 1)) - 1
    return ((row >> 1) & low) | ((row >> 2) & ~low)


def fixed_field(p, d, b):
    length = d - b - 2 * log2_exact(p) - 4
    assert length >= 2 and length % 2 == 0
    return ((1 << (length // 2 + 1)) - 1) << (d - 2 - length)


def place(codes, d, b):
    p = len(codes)
    u = log2_exact(p)
    fixed = fixed_field(p, d, b)
    assert d * b <= p - d
    rows = []
    for i in range(d):
        rows.append(sum(1 << ((i + j) % d) for j in range(d // 2)))
    for i in range(d, p):
        a, t = divmod(i - d, b)
        flag = (codes[a] >> t) & 1 if a < d else 0
        row = fixed | codes[i] | (pair_code(i, u) << b)
        row |= (1 << (1 - flag)) << (b + 2 * u)
        rows.append(spread(row, d))
    return rows


def extract(rows, d, b):
    packed = [gather(row, d) for row in rows[d:]]
    shift = b + 2 * log2_exact(len(rows))
    special = [sum((packed[i * b + j] >> shift & 1) << j for j in range(b))
               for i in range(d)]
    return special + [row & ((1 << b) - 1) for row in packed]


def address_checks(rows, d):
    """Test the promises, the matching and all one-hot substitutions."""
    p = len(rows)
    assert len(set(rows)) == p
    assert all(row.bit_count() == d // 2 and row < 1 << d for row in rows)
    assert all((rows[j] >> j) & 1 for j in range(d))
    columns = set()
    for j in range(d):
        ej = 1 << j
        z = ((1 << d) - 1) ^ ej
        special = sum(((x >> j) & 1) << i for i, x in enumerate(rows[:d]))
        assert special.bit_count() == d // 2
        columns.add(special)
        for row in rows:
            target = row >> j & 1
            assert bool(row & ej) == target       # graph, u = e_i
            assert (row & ej).bit_count() % 2 == target  # Az and bilinear
            assert (row & ~z != 0) == target     # negate the conjunction
    assert len(columns) == d
    assert 2 * p - 2 + 2 * d - 2 + d + 2 * p <= 8 * (p + d)


def positive_checks(rows, d, b, y, pi, width):
    """Synthesize the AND, OR and XOR circuits symbolically by disjoint supports."""
    p = len(rows)
    k = len(y)
    u = log2_exact(p)
    shift = b + 2 * u
    assert p == 2 * k and sorted(pi) == list(range(k))
    gates = 0

    def join(a, c):
        nonlocal gates
        assert not a & c
        gates += 1
        return a | c

    def fold(items):
        it = iter(items)
        acc = next(it, 0)
        for item in it:
            acc = join(acc, item)
        return acc

    groups = []
    for low in range(0, b, width):
        size = min(width, b - low)
        library = [0]
        for j in range(size):
            library += [join(z, 1 << (low + j)) if z else 1 << (low + j)
                        for z in library]
        groups.append((low, library))
    payload = [fold(table[(word >> low) & (len(table) - 1)] for low, table in groups)
               for word in y]
    assert payload == y
    fixed = fixed_field(p, d, b) | (2 << shift)
    tag = [fold(1 << j for j in range(d - 2) if fixed >> j & 1)]
    for j in range(u):
        tag = [join(tag[i % len(tag)], 1 << (b + 2 * j + (i >> j)))
               for i in range(2 * len(tag))]
    for i in range(p):
        addr = i if i < k else pi[i - k]
        if i < d * (b + 1):
            support = fold(1 << j for j in range(d) if rows[i] >> j & 1)
        else:
            support = spread(join(payload[addr], tag[i]), d)
        assert support == rows[i]
        if i >= d:
            assert gather(rows[i], d) & ((1 << b) - 1) == y[addr]
    assert gates <= (len(groups) * (1 << width) + k * (len(groups) - 1)
                     + 3 * p + d + d * d * (b + 1))


def check_layout():
    rng = Random(20270101)
    count = positive = 0
    for p, d, w in [(1024, 64, 2), (2048, 64, 6), (2048, 64, 10), (2048, 64, 16)]:
        k, b = p // 2, w + 2 * log2_exact(d)
        # Identify every position before and after the rearrangement by a unique code.
        for bit in range((p * b).bit_length()):
            codes = [sum((((i * b + j + 1) >> bit) & 1) << j for j in range(b))
                     for i in range(p)]
            assert extract(place(codes, d, b), d, b) == codes
        for trial in range(10):
            pi = list(range(k))
            rng.shuffle(pi)
            y = [rng.randrange(1 << w) for _ in range(k)]
            if trial < 2:
                y = [trial * ((1 << w) - 1)] * k
            x = [y[i] for i in pi] if trial < 7 else [rng.randrange(1 << w) for _ in range(k)]
            codes = [balance(z, w, d) for z in y + x]
            rows = place(codes, d, b)
            assert [unbalance(c, w, d) for c in extract(rows, d, b)] == y + x
            address_checks(rows, d)
            if trial < 7:
                for width in (1, 3, 5):
                    positive_checks(rows, d, b, codes[:k], pi, width)
                positive += 1
            count += 1
    print(f"layouts {count}, permutation cases {positive}, symbolic block widths 1,3,5")


def check_balance():
    count = 0
    for w in range(2, 17, 2):
        for word in range(1 << w):
            code = balance(word, w, 64)
            assert code.bit_count() == w // 2 + 6
            assert unbalance(code, w, 64) == word
            count += 1
    print(f"balanced words {count}")


def check_constants():
    # Normalize all lengths by N = 2**n. No exponentially long object is built.
    lam = Fraction(1, 1 << 272)
    eps = 256 * lam
    assert eps == Fraction(1, 1 << 264)
    tests = 0
    for exp in [300, 333, 512, 1024]:
        for offset in (-1, 0, 1):
            n = (1 << exp) + offset
            r = (n - 1).bit_length()
            Q = 1 << r
            d = 1 << (275 + r)
            p_rel = Fraction(1, d)
            assert p_rel == lam / (8 * Q)
            h = n - 276 - r
            v = n - 4 * r
            w = d - 24 * Q
            assert w == (1 - 3 * lam) * d
            assert w >= (1 << 267) * h and v > 0
            b = w + 2 * log2_exact(d)
            length = d - b - 2 * (h + 1) - 4
            assert length == 24 * Q - 2 * n - 4 and length >= 2 and length % 2 == 0
            assert n >= 4 * log2_exact(d)  # p >= d**3
            assert d * (b + 1) <= d**3
            T_rel = Fraction(w, 2 * d)
            assert T_rel == (1 - 3 * lam) / 2
            assert Fraction(1, 2 * n) - T_rel / n >= 12 * p_rel
            groups = (b + v - 1) // v
            # Explicit terms of the construction. No constant hidden in O(.) is tested.
            assert Fraction(b, 2 * d * v) - T_rel / n < p_rel
            assert Fraction(groups, 1 << (4 * r)) < p_rel
            b_plus = (1 + lam) / (2 * n) + 8 * (p_rel + Fraction(1, d**3))
            assert b_plus * n < 1
            # N = p*d >= d**4. Bound the 2n term without expanding N.
            assert b_plus + Fraction(n + 2, d**4) <= 1
            assert (n + 6) * b_plus + Fraction(2 * n, d**4) < (1 + eps) * T_rel
            tests += 1
    print(f"exact normalized inequalities {tests}")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    check_balance()
    check_layout()
    check_constants()
