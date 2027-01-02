# Copyright (c) 2026-2027 Arist Kojevnikov. All rights reserved.
# Released under Apache 2.0 as described in the file LICENSE.
"""Finite layout checks for the compression argument. Python 3.10+ without -O.

The two-vertex base graph has parallel edges and two loops. The checks
cover slot labels, degrees and XOR masks. A separate check exercises the
ranked offset and product requests on variable-width stream data.
"""

from collections import Counter, defaultdict
from itertools import product
from math import isqrt
from random import Random


D = 4
M = 2 * D**2
K = 4 * M * D
COPIES = 4

# Base endpoint, port, other endpoint, other port, and masks on omega, i, g.
EDGES = (
    (0, 0, 0, 1, 0, 1, 1),
    (1, 0, 1, 1, 16, 0, 2),
    (0, 2, 1, 2, 7, 2, 3),
    (0, 3, 1, 3, 47, 3, 0),
)


def color(v, w, i, g):
    r, s, b = w >> 4, (w >> 1) & 7, w & 1
    trans = b ^ (i << 1) ^ g
    return b ^ (((r ^ v) & (s ^ trans)).bit_count() & 1)


def home_neighbor():
    ends = {}
    for a, j, b, l, _, _, dg in EDGES:
        ends[a, j] = b, dg
        ends[b, l] = a, dg
    assert len(ends) == 2 * D

    def neighbor(o, j):
        b, dg = ends[o[0], j]
        return b, o[1] ^ dg
    return neighbor


def check_layout():
    groups = list(product(range(2), range(COPIES)))
    neighbor = home_neighbor()
    samples = list(product(range(COPIES), range(D), range(4*M)))
    scores = [0] * (4*M)
    total = 0
    for edge, (a, _, b, _, dw, di, dg) in enumerate(EDGES):
        for g, i, w in samples:
            # Exercise the integer comparison with beta=3/2. This exponent
            # is just an example for checking the averaging operation.
            width = (edge + 5*w + 17*i + 29*g) % 23
            cost = isqrt(width**3)
            total += cost
            for shift in range(4*M):
                if color(a, w ^ shift, i, g) != color(b, w ^ dw ^ shift, i ^ di, g ^ dg):
                    scores[shift] += cost
    assert sum(scores) == 2*M*total
    shift = scores.index(max(scores))
    assert 2*scores[shift] >= total

    for move in (False, True):
        def place(o, i, c):
            return neighbor(o, i) if move and c else o

        # A slot has one fixed base description for all remaining copies.
        # Each copy at the first end must see the same relative XOR shift.
        slots = defaultdict(list)

        def connect(tag, left, right, count):
            for l in range(count):
                slots[tag, l].append((left, right))

        group_sizes = Counter()
        for o in groups:
            for i, w in product(range(D), range(4*M)):
                c = color(o[0], w ^ shift, i, o[1])
                group_sizes[place(o, i, c)] += 1
        assert group_sizes == Counter({o: K for o in groups})

        bundles = Counter()
        for edge, (a, j, b, l, dw, di, dg) in enumerate(EDGES):
            for g, i in product(range(COPIES), range(D)):
                freq = Counter()
                for w in range(4*M):
                    left, right = (a, g), (b, g ^ dg)
                    x = color(a, w ^ shift, i, g)
                    y = color(b, w ^ dw ^ shift, i ^ di, g ^ dg)
                    rank = freq[x, y]
                    freq[x, y] += 1
                    if x == y:
                        connect(("same", edge, i, x, rank),
                                place(left, i, x), place(right, i ^ di, y), 1)
                    elif x == 1:
                        assert right == neighbor(left, j)
                        bundles[left, i, j] += 1
                    else:
                        assert left == neighbor(right, l)
                        bundles[right, i ^ di, l] += 1
                assert len(freq) == 4 and set(freq.values()) == {M}
        for o, i, j in product(groups, range(D), range(D)):
            assert bundles[o, i, j] == M
            x, y = neighbor(o, j), neighbor(o, i)
            key = o[0], i, j
            if i == j:
                # The width is zero on a move, but the slot still exists.
                connect(("diag", key), o, x, M)
            elif i < j:
                if move:
                    connect(("xy", key), x, y, 2*M)
                else:
                    connect(("xo", key), x, o, 3*M//4)
                    connect(("yo", key), y, o, 3*M//4)
                    connect(("xy", key), x, y, M//2)

        degree = Counter()
        for copies in slots.values():
            assert len(copies) == COPIES
            assert len({(a, b, g ^ h) for (a, g), (b, h) in copies}) == 1
            assert {g for (_, g), _ in copies} == set(range(COPIES))
            for left, right in copies:
                degree[left] += 1
                degree[right] += 1
        assert degree == Counter({o: K*D for o in groups})
        name = "move" if move else "stay"
        print(name, "base slots", len(slots), "lifted slots", len(slots)*COPIES,
              "ends per group", K*D)


def check_uniform_demands():
    # The bit-label exchange and two successive word shifts of Section 12.
    cases = 0
    for h in range(1, 10):
        b = 1 << (h.bit_length() - 1)
        low = b - 1

        def exchange(label):
            word, pos = divmod(label, b)
            return ((word & ~low) | pos) * b + (word & low)

        size = (1 << h) * b
        for label in range(size):
            first = label ^ (((1 << h) - 1) * b)
            for shift in range(b):
                assert exchange(exchange(first) ^ (shift * b)) == first ^ shift
                cases += 1
    print("bit exchanges with inner shifts", cases)


def check_ranked_leaves():
    """Exercise both table operations using the bit layout from Section 9.4."""
    rng = Random(157)
    cases = visits = crossings = 0

    def check(H, mask, left, right):
        nonlocal cases, visits, crossings
        J, b = len(left), H.bit_length()
        j = J.bit_length() - 1
        limit, control = H // 4, H // 2 - H // 4
        word = 1 << (8 * H - 1).bit_length()
        assert J == 1 << j and len(right) == J and mask < J
        assert 1 + j + 2 * (J + 1) * b + 7 <= control
        widths = (left, right)
        fields = [[rng.getrandbits(w) for w in port] for port in widths]
        memory = []
        cache = 0
        pos = 0
        for e, port, values in zip((0, mask), widths, fields):
            for x in (e, *port):
                assert 0 <= x < 1 << b
                cache |= x << pos
                pos += b
            tape = bits = 0
            for x, w in zip(values, port):
                tape |= x << bits
                bits += w
            memory.append([(tape >> p) & ((1 << word) - 1) for p in range(0, bits, word)])
        cache |= 93 << pos  # short local data

        def decode(request):
            assert request.bit_length() <= H // 2
            key, payload = request & ((1 << control) - 1), request >> control
            op, rank, data = key & 1, (key >> 1) & (J - 1), key >> (1 + j)
            ports = []
            for _ in range(2):
                block = [(data >> (p * b)) & ((1 << b) - 1) for p in range(J + 1)]
                ports.append((block[0], block[1:]))
                data >>= (J + 1) * b
            assert data == 93
            masses = [sum(ws[i ^ e] for e, ws in ports) for i in range(J)]
            assert max(masses) <= limit

            def leaves(a, length):
                if sum(masses[a:a + length]) <= limit:
                    yield a, length
                else:
                    half = length // 2
                    yield from leaves(a, half)
                    yield from leaves(a + half, half)

            intervals = list(leaves(0, J))
            start, size = intervals[rank]
            spans, result = [], []
            for e, ws in ports:
                lo = (start ^ e) & -size
                offset, count = sum(ws[:lo]), sum(ws[lo:lo + size])
                assert max(offset, count) < 1 << (j + b)
                spans.append((offset, count))
                if op:
                    fragment = {}
                    for i in range(lo, lo + size):
                        fragment[i ^ e] = payload & ((1 << ws[i]) - 1)
                        payload >>= ws[i]
                    result.append([fragment[i] for i in range(start, start + size)])
            assert payload == 0
            if op:
                return list(zip(*result))
            return spans, rank + 1 == len(intervals)

        obtained = []
        for rank in range(J):
            key = (cache << (1 + j)) | (rank << 1)
            spans, last = decode(key)
            payload = bits = 0
            for bank, (offset, count) in zip(memory, spans):
                if count:
                    q, r = divmod(offset, word)
                    data = bank[q] >> r
                    if r + count > word:
                        data |= bank[q + 1] << (word - r)
                        crossings += 1
                    payload |= (data & ((1 << count) - 1)) << bits
                    bits += count
            assert bits <= limit
            obtained.extend(decode(key | 1 | (payload << control)))
            visits += 1
            if last:
                break
        assert last and obtained == [(fields[0][i], fields[1][i ^ mask]) for i in range(J)]
        cases += 1

    for mask, widths in product(range(4), product((0, 64), repeat=8)):
        check(515, mask, widths[:4], widths[4:])
    for mask in (0, 5, 65, 127):
        check(16384, mask, [4095] * 128, [1] * 128)
        check(16384, mask, [rng.randrange(64) for _ in range(128)],
              [rng.randrange(3969) for _ in range(128)])
    assert crossings > 0
    print("ranked caches", cases, "leaf pairs of requests", visits, "crossings", crossings)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    check_layout()
    check_uniform_demands()
    check_ranked_leaves()
