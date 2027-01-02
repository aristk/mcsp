# Copyright (c) 2027 Arist Kojevnikov. All rights reserved.
# Released under Apache 2.0 as described in the file LICENSE.
"""Finite checks for the four-list and partial-matching argument. Python 3.10+."""

from collections import Counter
from itertools import permutations, product
from math import comb, factorial


def masks(n):
    return [tuple(i for i in range(n) if b >> i & 1) for b in range(1 << n)]


def compact(data, selected, q):
    # A deterministic order with possible holes. The two sides need not have
    # their blanks in the same places.
    res = [None] * q
    for i in reversed(selected):
        j = i % q
        while res[j] is not None:
            j = (j + 1) % q
        a, b, x = data[i]
        # The flag is the high bit of the combined two-address field.
        width = (len(data) - 1).bit_length()
        res[j] = ((1 << (2 * width)) | (a << width) | b, x, 0, 0)
    return tuple(row if row is not None else (0, 0, 0, 0) for row in res)


def ordered_blanks(right, inverse):
    last = -1
    for row, i in zip(right, inverse):
        if row[0] == 0:
            if i <= last:
                return False
            last = i
    return True


def check_blank_maps():
    # Test every possible placement of the blanks, independent of compaction.
    cases = 0
    for q in range(7):
        counts = Counter()
        for blanks in masks(q):
            left = [int(i not in blanks) for i in range(q)]
            for p in permutations(range(q)):
                right = tuple((left[i], 0, 0, 0) for i in p)
                if ordered_blanks(right, p):
                    # Right slots and sources of the real entries fix the rest.
                    real = tuple((j, i) for j, i in enumerate(p) if left[i])
                    counts[blanks, real] += 1
                    if not real:
                        assert p == tuple(range(q))
                cases += 1
        assert set(counts.values()) == {1}
        assert len(counts) == sum(comb(q, b)**2 * factorial(q - b) for b in range(q + 1))
    print("blank patterns and inverse maps", cases)


def check_match(n=3):
    all_sets = masks(n)
    subsets = [[b for b in range(1 << n) if (b & j) == b] for j in range(1 << n)]
    maps = list(product(range(n), repeat=n))
    values = list(product(range(2), repeat=n))
    slots = list(permutations(range(n)))
    cases = repeated = 0
    for a, b in product(maps, values):
        table = [(i, a[i], b[i]) for i in range(n)]
        solutions = Counter()
        for f in all_sets:
            rows = compact(table, f, n)
            for p in slots:
                # The right-to-left map already fixes the forward map.
                right = tuple(rows[i] for i in p)
                if ordered_blanks(right, p):
                    solutions[right] += 1
        for d, c in product(maps, values):
            queries = [(d[i], i, c[i]) for i in range(n)]
            errs = sum(1 << i for i in range(n) if table[d[i]] != queries[i])
            hits = [solutions[compact(queries, part, n)] for part in all_sets]
            for i, part in enumerate(all_sets):
                assert hits[i] == int((errs & i) == 0)
                if len({d[j] for j in part}) < len(part):
                    repeated += 1
                    assert hits[i] == 0
            by_size = [0] * (n + 1)
            for j, sub in enumerate(subsets):
                signed = sum((-1) ** (j ^ i).bit_count() * hits[i] for i in sub)
                assert signed == (-1) ** j.bit_count() * int((j & errs) == j)
                by_size[j.bit_count()] += signed
            for cap in range(errs.bit_count(), n + 1):
                assert sum(by_size[:cap + 1]) == int(errs == 0)
            cases += 1
    print(f"Table inputs {cases}, subsets {cases * len(all_sets)}, repeated requests {repeated}")


def check_lists():
    # k=2, one bit per word. Enumerate all maps, binary lists, four fixed
    # lists and four supplied lists. Each two-bit integer represents a list.
    k = 2
    word = range(1 << k)
    maps = list(product(range(k), repeat=k))

    def moved(x, p):
        return sum(((x >> i) & 1) << j for j, i in enumerate(p))

    count = perfect = 0
    for a, p in product(maps, repeat=2):
        bad_a = sum((a[p[j]] != j) << j for j in range(k))
        bad_p = sum((p[a[i]] != i) << i for i in range(k))
        left = [moved(x, p) for x in word]
        right = [moved(y, a) for y in word]
        for x, y, u1, u2, v3, v4 in product(word, repeat=6):
            success = 0
            c = left[x] ^ y
            for v1, v2, u3, u4 in product(word, repeat=4):
                z1 = bad_a | (left[u1] ^ v1)
                z2 = bad_a | (left[u2] ^ v2)
                z0 = bad_a | (left[u1 ^ x] ^ (v1 ^ y))
                z3 = bad_p | (right[v3] ^ u3)
                z4 = bad_p | (right[v4] ^ u4)
                forward = c | z1 | z2
                reverse = z3 | z4
                assert forward == z0 | z1 | z2
                if forward == reverse == 0:
                    success += 1
                    assert (v1, v2, u3, u4) == (left[u1], left[u2], right[v3], right[v4])
            count += 4**4
            assert success == int(not (bad_a | c))
            perfect += success
    print(f"Four-list assignments {count}, perfect completions {perfect}")


def basis(targets, p, size):
    # Finite differences on consecutive representatives.
    row = list(targets)
    result = []
    for _ in range(size):
        result.append(row[0])
        row = [(b - a) % p for a, b in zip(row, row[1:])]
    return result


def value(c, n, p):
    return sum(a * comb(n, j) for j, a in enumerate(c)) % p


def nested(samples, p):
    """Express b + (X - a) Q directly in the integer binomial basis modulo p."""
    if not samples:
        return []
    a, b = samples[0]
    reduced = [(x, 0 if x == a else (y - b) * pow(x - a, -1, p) % p)
               for x, y in samples[1:]]
    q = nested(reduced, p)
    c = [b] + [0] * len(q)
    for j, v in enumerate(q):
        c[j] += (j - a) * v
        c[j + 1] += (j + 1) * v
    return [v % p for v in c]


def check_subsets():
    classes = collisions = residues = 0
    for p in (2, 3, 5, 7):
        for labels in product((-1, 0, 1), repeat=p):
            xs = [i for i in range(p) if labels[i] >= 0]
            if not xs:
                continue

            def interpolate(z):
                result = 0
                for i in xs:
                    term = labels[i]
                    for j in xs:
                        if i != j:
                            term = term * (z - j) * pow(i - j, -1, p) % p
                    result += term
                return result % p

            c = basis([interpolate(z) for z in range(len(xs))], p, len(xs))
            samples = [(i, labels[i]) for i in xs]
            assert nested(samples, p) == c  # Compare with independent interpolation.
            # Force d > p and pass repeated residues to the recursion itself.
            repeated = samples + [samples[i % len(xs)] for i in range(p)]
            longer = nested(repeated, p)
            assert len(longer) == len(repeated) > p
            for n in range(3 * p):
                assert value(c, n, p) == interpolate(n)
                if n % p in xs:
                    assert value(longer, n, p) == labels[n % p]
                    collisions += int(n >= p)
            classes += 1
        for e in (p, p * p):
            if e > 9:
                continue
            for labels in product(range(2), repeat=e):
                c = basis(labels, p, e)
                for n in range(3 * e):
                    assert value(c, n, p) == labels[n % e]
                residues += 1
    print(f"Partial Boolean targets {classes}, repeated residues {collisions}, residue tables {residues}")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions to run these checks")
    check_blank_maps()
    check_match()
    check_lists()
    check_subsets()
