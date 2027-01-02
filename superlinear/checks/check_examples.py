# Copyright (c) 2026-2027 Arist Kojevnikov. All rights reserved.
# Released under Apache 2.0 as described in the file LICENSE.
"""Standalone checks for the table restriction and the sparse error test.

Python 3.10+ without -O. Asymptotic lower bounds are proved in the text.
These checks use exact integers, including for the large powers of two.
"""

from fractions import Fraction
from itertools import permutations, product
from math import comb


def floor(x):
    return x.numerator // x.denominator


def log_floor(x):
    # x >= 1. This avoids rounding around a power of two.
    h = x.numerator.bit_length() - x.denominator.bit_length()
    return h - int((1 << h) > x)


def ceil_log(x):
    return (x - 1).bit_length()


def mux_blocks(q):
    """The address lengths in the alternating OR/AND tree."""
    widths = []
    if q < 16:
        return [q]
    while q >= 32:
        widths.append((q + 1) // 2)
        q //= 2
    return widths + [q - 7, 4, 3]


def check_mux_depth():
    # Bound recursive terms by induction. Use the actual arrival times
    # of the preceding tests at each join, including the last two blocks.
    assert mux_blocks(0) == [0] and ceil_log(1) == 0
    sizes = set(range(1, 8193))
    sizes.update((1 << e) + s for e in range(13, 65) for s in (-1, 0, 1))
    for q in sorted(sizes):
        blocks = mux_blocks(q)
        assert sum(blocks) == q and blocks[-1] <= 15
        if q < 16:
            assert q + ceil_log(q + 1) <= q + 4
            continue
        assert blocks[-2:] == [4, 3] and 9 <= blocks[-3] <= 24
        assert all(b >= i + 3 for i, b in enumerate(reversed(blocks)))
        d = ceil_log(blocks[-1] + 1)
        for i in reversed(range(len(blocks))):
            if i:
                d = max(d, ceil_log(blocks[i - 1]))
            d += blocks[i]
        assert d <= q + 2
        good = max(d, max(map(ceil_log, blocks)) + ceil_log(len(blocks))) + 1
        errors = None
        for b in sorted(blocks, reverse=True):
            term = 1 + max(ceil_log(b), q - b + 4)
            errors = term if errors is None else max(errors, term) + 1
        assert max(good, errors) + 1 <= q + 4
    print("multiplexer depth bounds", len(sizes))


def check_mux_reads():
    """Exhaust small trees, using one distinct formal signal per data pin."""
    def join(is_or, values):
        neutral = int(not is_or)
        values = set(values) - {neutral}
        if 1 - neutral in values:
            return 1 - neutral
        assert len(values) <= 1
        return next(iter(values), neutral)

    def decode(blocks, selectors, data):
        # Recursive exceptional pieces may overlap. Each must return the
        # same symbol, regardless of the values on the other data pins.
        if 0 in selectors:
            terms = []
            for i, key in enumerate(selectors):
                if key == 0:
                    rest = blocks[:i] + blocks[i+1:]
                    sub = {a[:i] + a[i+1:]: v for a, v in data.items() if not a[i]}
                    terms.append(decode(rest, selectors[:i] + selectors[i+1:], sub))
            return join(True, terms)

        def expand(path, reserved):
            i = len(path)
            is_or = i % 2 == 0
            values = [reserved] if i else []
            for pattern in range(int(i > 0), 1 << blocks[i]):
                child = path + (pattern,)
                match = int((selectors[i] == pattern) == is_or)
                if i + 1 == len(blocks):
                    values.append(join(not is_or, (match, data[child])))
                else:
                    values.append(expand(child, match))
            return join(is_or, values)

        return expand((), 0) if blocks else data[()]

    layouts = reads = 0
    for q in range(1, 8):
        for cuts in range(1 << (q - 1)):
            ends = [0] + [i + 1 for i in range(q-1) if cuts >> i & 1] + [q]
            blocks = [b-a for a, b in zip(ends, ends[1:])]
            entries = product(*(range(1 << b) for b in blocks))
            data = {addr: i+2 for i, addr in enumerate(entries)}
            for addr, expected in data.items():
                assert decode(blocks, addr, data) == expected
                reads += 1
            layouts += 1
    print("multiplexer partitions", layouts, "symbolic reads", reads)


def check_literal_rows():
    """Track physical rows, paired signs, and a partially filled column."""
    layouts = reads = literals = 0
    for g, p in ((2, 4), (2, 8), (4, 256)):
        # g is the number of free-bit assignments in a class.
        # Index a representative with phi(0) = 0 by its other g-1 bits.
        k = p * g
        def phi(a, z):
            return ((a << 1) >> z) & 1

        def row(s, z):
            u = s
            for a in range(1 << (g-1)):
                u ^= phi(a, z) << a
            return u * g + z

        def literal(s, word):
            sign = word & 1
            a = (word ^ (sign * ((1 << g) - 1))) >> 1
            return a, sign ^ ((s >> a) & 1)

        def read(pair, i):
            a, sign = pair
            return ((i // g >> a) & 1) ^ sign

        rows = [[row(s, z) for z in range(g)] for s in range(p)]
        assert sorted(i for group in rows for i in group) == list(range(k))
        for s in range(p):
            labels = set()
            for word in range(1 << g):
                pair = literal(s, word)
                labels.add(pair)
                for z, i in enumerate(rows[s]):
                    assert read(pair, i) == (word >> z) & 1
                    literals += 1
            assert len(labels) == 1 << g
        maps = permutations(range(p)) if p == 4 else (
            tuple((a * s + b) % p for s in range(p))
            for a, b in ((1, 0), (1, 1), (3, 5), (p-1, 0)))
        for pi in maps:
            inv = [pi.index(i) for i in range(p)]
            perm = {rows[s][z]: rows[pi[s]][z] for s in range(p) for z in range(g)}
            assert sorted(perm.values()) == list(range(k))
            for w, F in product((3, 5), (0, 1, k-1, k+1, 2*k)):
                y = [(j * 17 + (j >> 2) + (j >> 5)).bit_count() & 1 for j in range(k*w)]
                filler = [(i*i+3).bit_count() & 1 for i in range(F)]
                x = [y[j*k+perm[i]] for j in range(w) for i in range(k)]
                expected = y + x + filler
                columns = 2*w + (F+k-1)//k + 1
                expected += [0] * (columns*k - len(expected))
                for s in range(p):
                    for j in range(w + (F+k-1)//k + 1):
                        start = j if j < w else j+w
                        word = sum(expected[start*k+i] << z for z, i in enumerate(rows[s]))
                        left = literal(s, word)
                        right = literal(inv[s], word)
                        assert left[0] == right[0]
                        occurrences = [(start, s, left)]
                        if j < w:
                            occurrences.append((j+w, inv[s], right))
                        for phys, owner, pair in occurrences:
                            for i in rows[owner]:
                                assert read(pair, i) == expected[phys*k+i]
                                reads += 1
                layouts += 1
    print("literal checks", literals, "class layouts", layouts, "reads", reads)


def check_shapes():
    lam = Fraction(1, 1 << 272)
    eps = Fraction(1, 1 << 264)
    cs = [Fraction(1, 3), Fraction(2, 3), Fraction(1, 2), Fraction(99935, 100000)]
    cs += [p for d in (7, 37, 1000)
           for p in (Fraction(1, d), Fraction(d - 1, d))]
    sizes = [2**j + t for j in range(9, 15) for t in (-1, 0, 1)]
    for n, c in product(sizes, cs):
        N = 1 << n
        m = min(c, 1 - c)
        h = log_floor(lam * m * N / n)
        k = 1 << h
        w = floor((1 - 3 * lam) * m * N / k)
        T = k * w
        F = floor((c - m) * N)
        assert lam * m * N / (2 * n) < k <= lam * m * N / n
        assert n / (2 * lam) <= w <= 2 * n / lam and w >= (1 << 267) * h
        assert m * N / 2 <= T <= (1 - 3 * lam) * m * N
        assert 2 * T + F <= N
        assert T + F + n * k <= (c - 2 * lam * m) * N
        # Appendix A.4. These examples test the exact split, depth and
        # billing identities, independently of the asymptotic size margin.
        d = (n.bit_length() - 1).bit_length() - 2
        g = 1 << d
        p = k // g
        assert p*g == k and 1 << (g-1) <= h-d
        v = n - 4*ceil_log(n)
        L, Lp = v//g, v//(g+1)
        t = ceil_log(L)
        B = (w+Lp-1)//Lp + (F+k*L-1)//(k*L)
        M = T+F
        # The identity permutation supplies 2**M distinct YES tables.
        # Compare tree labels by squaring to avoid floating-point logs.
        assert 4*M > 3*c*N
        assert (16*(n+2))**2 <= n**3
        assert g*L <= v and (g+1)*Lp <= v
        assert L*B >= w and k*n*B <= 2*M*g
        assert (p*B-2*p)*(v-g-1)*g <= (g+1)*T + g*F
        depth = t+ceil_log(B)+7+h-d
        assert (1 << depth)*ceil_log(n) <= (1 << 11)*c*N
        assert B*(1 << (v+t+6))*n**3*lam*m <= (1 << 11)*N
        # Comparison with the n+8 construction that splits each column
        # into four. It uses no signed-literal dictionary.
        p = k // 4
        ell = n - (h - 2)
        v = n - 4 * (n - 1).bit_length()
        t = (v - 1).bit_length()
        B = (T + F + p * v - 1) // (p * v)
        assert p * (4 * w) == T and (1 << ell) * p == N
        assert p * (B - 1) * v <= T + F
        assert t + 6 + (B - 1).bit_length() <= ell + 7
        assert T + F + 6 * p * n <= (c - lam * m) * N
        s = (t - 1).bit_length() - 2
        q = 1 << s
        assert 2 * q <= t and q + 2 * s <= t
        assert 1 + (s - 1).bit_length() + s <= 2 * s + 2
        # Leading term including the optional Hamming ball allowance.
        assert (c + 2 * lam * m) * N - F <= (1 + eps / 2) * T
        if c <= Fraction(1, 2):
            assert F == 0
        if c == Fraction(1, 2):
            r = (n - 1).bit_length()
            assert h == n - 273 - r
            assert w == ((1 << 272) - 3) << r
            assert N - 2 * T == 3 * lam * N
    print("integer table shapes", len(sizes) * len(cs))


def check_prefix_bank():
    """All partial tables of up to eight bits, including the empty one."""
    cases = reads = 0
    for n in range(1, 4):
        N = 1 << n
        for ell in range(n + 1):
            d = 1 << ell
            for v in range(1, d + 1):
                groups = [range(i, min(i + v, d)) for i in range(0, d, v)]
                for M in range(N + 1):
                    blocks = (M + d - 1) // d
                    cost = blocks * (len(groups) + 2)
                    assert cost*d*v <= M*d + 3*M*v + d*d + 3*d*v
                    for data in range(1 << M):
                        terms = [tuple(tuple(i for i in g if data >> (b*d + i) & 1)
                                       for g in groups) for b in range(blocks)]
                        for addr in range(N):
                            high, low = divmod(addr, d)
                            result = any(high == b and any(low in s for s in row)
                                         for b, row in enumerate(terms))
                            assert result == (data >> addr & 1)
                            reads += 1
                        cases += 1
    print("prefix banks", cases, "addresses", reads)


def check_count_margin():
    # Normalize by N for lengths where 6b + 2n fits the uniform bound.
    # Since n >= 4 ceil(log n), 1/N <= 1/n**4.
    lam = Fraction(1, 1 << 272)
    tests = 0
    for exp, shift in product((300, 333, 512, 1024), (-1, 0, 1)):
        n = (1 << exp) + shift
        r = (n - 1).bit_length()
        assert n >= 4 * r
        margin = Fraction((1 << 280) * r, n)
        for c in (margin, Fraction(1, 2), 1 - margin):
            m = min(c, 1 - c)
            b = (c + lam * m) / n
            k = lam * m / n
            assert b + Fraction(n + 2, n**4) <= 1
            assert 6*b + k + Fraction(2*n + 1, n**4) <= 2 * lam * m
            assert 1 - (n + 6)*b - Fraction(2*n, n**4) >= (1 - 3*lam)*m
            tests += 1
    print("normalized counting margins", tests)


def quotient(A, w, n):
    return (A * (((1 << (2 * n)) + w - 1) // w)) >> (2 * n)


def check_table():
    divisions = tables = 0
    for n in range(1, 10):
        for w, A in product(range(1, 1 << n), range(1 << n)):
            assert quotient(A, w, n) == A // w
            divisions += 1
    for k, w in ((2, 1), (2, 3), (4, 1), (4, 2)):
        T = k * w
        for F in (0, 1, 2):
            M = T + F
            n = (M + T - 1).bit_length()
            N = 1 << n
            for pi in permutations(range(k)):
                def remap(addr):
                    if not M <= addr < M + T:
                        return addr
                    i = quotient(addr - M, w, n)
                    return pi[i] * w + (addr - M - i * w)

                src = [remap(addr) for addr in range(N)]
                for stored in product(range(2), repeat=M):
                    memory = stored + (0,) * (N - M)
                    expected = stored + tuple(
                        stored[pi[i] * w + j] for i in range(k) for j in range(w)
                    ) + (0,) * (N - M - T)
                    assert tuple(memory[a] for a in src) == expected
                    tables += 1
    print("reciprocal divisions", divisions, "one-copy table tests", tables)


def check_columns():
    """Track every source pin symbolically, including a partial final column."""
    layouts = addresses = partial = 0
    for n in range(1, 7):
        N = 1 << n
        for h in range(min(n, 3)):
            k = 1 << h
            for w in range(1, N // (2 * k) + 1):
                T = k * w
                for pi in permutations(range(k)):
                    x = [k * j + pi[i] for j in range(w) for i in range(k)]
                    for F in range(N - 2 * T + 1):
                        M = T + F
                        expected = list(range(T)) + x + list(range(T, M)) + [None] * (N - M - T)
                        for addr, pin in enumerate(expected):
                            j, i = addr >> h, addr & (k - 1)
                            row = pi[i] if w <= j < 2 * w else i
                            column = j if j < w else j - w
                            src = (column << h) | row
                            assert (src if src < M else None) == pin
                        layouts += 1
                        addresses += N
                        partial += int(F % k != 0)
    print("column layouts", layouts, "addresses", addresses, "partial filler columns", partial)


def check_shallow_rows():
    """Recover the source pin through the two intervals and inverse row map."""
    trials = reads = 0
    for p, width, v in product((1, 2, 4), (4, 8), (1, 3, 4, 5, 7)):
        T = p * width
        N = 4 * T
        mask = (1 << (v - 1).bit_length()) - 1
        for F in range(2 * T + 1):
            M = T + F
            # A group's first copy stops at the end of y. Its shifted copy
            # covers x and the filler. Keep the low-bit tables independent.
            groups = []
            for start in range(0, (M + p - 1) // p, v):
                stop = min(start + v, (M + p - 1) // p)
                for shift, end in ((0, min(stop, width)), (width, stop)):
                    if start < end:
                        low = {(u + shift) & mask: u for u in range(start, end)}
                        assert len(low) == end - start
                        groups.append((start + shift, end + shift, low))
            columns = []
            for j in range(N // p):
                hits = [low[j & mask] for lo, hi, low in groups if lo <= j < hi]
                assert len(hits) <= 1
                columns.append(hits[0] if hits else None)
            for pi in permutations(range(p)):
                inv = [pi.index(r) for r in range(p)]
                expected = (list(range(T)) + [j * p + pi[i] for j in range(width)
                                               for i in range(p)] +
                            list(range(T, M)) + [None] * (N - M - T))
                actual = [None] * N
                for j, col in enumerate(columns):
                    for row in range(p):
                        i = inv[row] if width <= j < 2 * width else row
                        if col is not None and col * p + row < M:
                            actual[j * p + i] = col * p + row
                assert actual == expected
                trials += 1
                reads += N
    print("shallow layouts", trials, "addresses", reads)


def check_repair():
    """All four-slot permutations, including repeated addresses and no marks.

    Two possible addresses, two queries and two table slots. Enumerate
    guessed flags and orders. A valid forward order fixes the inverse order.
    """
    traces = inputs = 0
    for d, wanted, table, marked in product(product(range(2), repeat=2), repeat=4):
        need = all(wanted[j] != table[d[j]] for j in range(2) if marked[j])
        seen = 0
        for flags in product(range(2), repeat=2):
            # Slot keys include the original slot, even for padding.
            rows = [(0, d[j], 1, j) if marked[j] else (1, 0, 0, j) for j in range(2)]
            rows += [(0, i, 0, i+2) if flags[i] else (1, 0, 0, i+2) for i in range(2)]
            for order in permutations(range(4)):
                traces += 1
                trace = [rows[i] for i in order]
                if trace != sorted(trace):
                    continue
                active = [r for r in trace if not r[0]]
                if any(not kind and (i+1 == len(active) or active[i+1][1:3] != (a, 1))
                       for i, (_, a, kind, _) in enumerate(active)):
                    continue
                answers = [0] * 4
                last = None
                for _, a, kind, pos in active:
                    if not kind:
                        last = (a, table[pos-2])
                    elif last is None or last[0] != a:
                        break
                    else:
                        answers[pos] = last[1]
                else:
                    seen += all(answers[j] != wanted[j] for j in range(2) if marked[j])
        assert seen == int(need)
        inputs += 1
    print("sparse read inputs", inputs, "candidate traces", traces)


def check_witness_counts():
    tests = 0
    for r in range(1, 9):
        bound = 1 << r
        for num in range(4 * bound):
            total = sum(comb(num, i) for i in range(1, min(num + 1, bound)))
            assert total % 2 == int(num % bound != 0)
            tests += 1
    print("witness counts modulo powers of two", tests)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    check_shapes()
    check_mux_depth()
    check_mux_reads()
    check_literal_rows()
    check_count_margin()
    check_prefix_bank()
    check_table()
    check_columns()
    check_shallow_rows()
    check_repair()
    check_witness_counts()
