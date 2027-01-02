# Copyright (c) 2026-2027 Arist Kojevnikov. All rights reserved.
# Released under Apache 2.0 as described in the file LICENSE.
"""Finite checks for the MCSP manuscript. Python 3.10+, no packages.

These examples do not assert the asymptotic existence of the anchors or of
short circuit descriptions. All inputs in the examples are finite bit strings.
"""

from collections import Counter
from fractions import Fraction
from itertools import combinations, permutations, product
from math import comb, prod
from random import Random


def splice(u, z, b):
    return (u & b) | (z & ~b)


def check_entropy(records, masks, n, size):
    """Compare multiples of conditional entropies by integer products."""
    count = len(records)
    assert count

    def mass(frequencies):
        return prod(t**t for t in frequencies.values())

    def conditional(target, given, cap):
        # 2^(count * H(target | given)) for uniform records.
        joint = Counter((given(*p), target(*p)) for p in records)
        marginal = Counter(given(*p) for p in records)
        actual = Fraction(mass(marginal), mass(joint))
        assert actual <= cap**count

    delta = Fraction(size << n, count)  # 2^Delta
    for b, c in masks:
        conditional(lambda u, v, z, t: v & c,
                    lambda u, v, z, t: (u & b, z, t), delta**2)
        conditional(lambda u, v, z, t: z & b,
                    lambda u, v, z, t: (t & c, u, v), delta**2)
    last = Fraction(size**2, count)
    conditional(lambda u, v, z, t: u, lambda u, v, z, t: (v, z, t), last)
    conditional(lambda u, v, z, t: t, lambda u, v, z, t: (z, u, v), last)
    unions = [masks[0][j] | masks[1][j] | masks[2][j] for j in (0, 1)]
    diff = abs(unions[0].bit_count() - unions[1].bit_count())
    assert 1 << (diff + n) <= delta**8 * size


def check_splices():
    """Check the entropy bounds and the two explicit reconstruction maps."""
    n = 3
    vectors = range(1 << n)
    full = (1 << n) - 1
    pairs = list(product(vectors, repeat=2))
    rng = Random(31)
    cases = 0
    for _ in range(90):
        relation = [p for p in pairs if p[0] == p[1] or rng.randrange(5) < 3]
        masks = rng.choices(pairs, k=3)

        def extensions(a, b, x, y):
            return [r for r in relation if r[0] & a == x & a and r[1] & b == y & b]

        u_codes, w_codes = {}, {}
        visible = [Counter() for _ in masks]
        b_all = c_all = 0
        for b, c in masks:
            b_all |= b
            c_all |= c
        # Choose at most one witness for each (u,t).
        seen = set()
        records = []
        for (u, v), (z, t) in product(relation, repeat=2):
            addition = u ^ z, v ^ t
            if (u, t) in seen or addition not in relation:
                continue
            configs = [(splice(u, z, b), splice(v, t, c)) for b, c in masks]
            swaps = [(splice(z, u, b), splice(t, v, c)) for b, c in masks]
            if any(r not in relation for r in configs + swaps):
                continue
            seen.add((u, t))
            records.append((u, v, z, t))
            first, second = [], []
            for j, (b, c) in enumerate(masks):
                first.append(extensions(b, full ^ c, u, t).index(configs[j]))
                second.append(extensions(full ^ b, c, u, t).index(swaps[j]))
                visible[j][u & b, t & ~c] += 1
            u_code = (z, t, u & b_all, tuple(first), v & ~c_all,
                      extensions(0, full, 0, v ^ t).index(addition))
            w_code = (u, v, t & c_all, tuple(second), z & ~b_all,
                      extensions(full, 0, u ^ z, 0).index(addition))
            assert u_code not in u_codes and w_code not in w_codes
            u_codes[u_code], w_codes[w_code] = (u, v), (z, t)
            cases += 1
        check_entropy(records, masks, n, len(relation))
        for (b, c), freq in zip(masks, visible):
            limit = 1 << (n - b.bit_count() + c.bit_count())
            assert max(freq.values(), default=0) <= limit

    for a, b, c in product(vectors, repeat=3):
        triple = (4*(a | b | c).bit_count()
                  - 2*sum(x.bit_count() for x in (a | b, a | c, b | c))
                  + sum(x.bit_count() for x in (a, b, c)))
        assert triple == (a ^ b ^ c).bit_count()
    print("splices in both orders", cases, "triple identities", len(vectors)**3)


def check_linearity():
    """Full truth tables on three bits, and single corruptions on four bits."""
    cases = 0
    for n in (3, 4):
        size = 1 << n
        inputs = range(size)
        fs = range(1 << size) if n == 3 else [
            sum((((a & x).bit_count() & 1) ^ (x == j)) << x for x in inputs)
            for a in inputs for j in inputs
        ]
        for bits in fs:
            b = [(bits >> x) & 1 for x in inputs]
            bad = sum(b[x ^ y] ^ b[x] ^ b[y] for x, y in product(inputs, repeat=2))
            walsh = [sum((-1)**(b[x] ^ ((a & x).bit_count() & 1)) for x in inputs)
                     for a in inputs]
            assert sum(t**2 for t in walsh) == size**2
            assert sum(t**3 for t in walsh) == size * (size**2 - 2*bad)
            assert (size - max(walsh)) * size <= 2 * bad
            if bad*6 < size**2:
                counts = [sum(b[x ^ z] ^ b[z] for z in inputs) for x in inputs]
                assert all(2*min(c, size-c)*size <= 4*bad for c in counts)
                fixed = [int(2*c > size) for c in counts]
                assert all(fixed[x ^ y] == fixed[x] ^ fixed[y]
                           for x, y in product(inputs, repeat=2))
                assert sum(fixed[x] != b[x] for x in inputs)*size <= 2*bad
            cases += 1
    print("coordinate corrections", cases)


def check_five_anchors():
    """Every pair of address maps, payloads and five guessed lists for k=2."""
    rows = list(product(range(2), repeat=2))
    u0, u1, u2, v3, v4 = (0, 1), (1, 0), (1, 1), (1, 0), (0, 0)
    # The truncated sum is used only when the hypothesized error limit holds.
    weight = [[sum(m & ~err == 0 and m.bit_count() <= limit for m in range(16)) % 2
               for limit in range(5)] for err in range(16)]
    hist = Counter()
    for a, p, x, y in product(rows, repeat=4):
        value = all(a[i] == j and x[i] == y[j] for j, i in enumerate(p))
        parities = [0]*5
        unique = 0
        for v0, v1, v2, u3, u4 in product(rows, repeat=5):
            err = 0
            counts = [0]*4
            for j, i in enumerate(p):
                common = a[i] != j or x[i] != y[j] or u0[i] != v0[j]
                counts[0] += common or u1[i] != v1[j]
                counts[1] += common or u2[i] != v2[j]
                if common or u1[i] != v1[j] or u2[i] != v2[j]:
                    err |= 1 << j
            for i, j in enumerate(a):
                common = p[j] != i or y[j] != x[i] or v0[j] != u0[i]
                counts[2] += common or u3[i] != v3[j]
                counts[3] += common or u4[i] != v4[j]
                if u3[i] != v3[j] or u4[i] != v4[j]:
                    err |= 1 << (i+2)
            num = err.bit_count()
            assert num <= sum(counts) <= 4*max(counts)
            hist[num] += 1
            unique += not err
            for limit in range(num, 5):
                parities[limit] ^= weight[err][limit]
        assert unique == value and parities == [value]*5
    print("five anchors", sum(hist.values()), "witnesses by #errors", sorted(hist.items()))


def stable(block):
    """The inverse transfer map breaks ties, including between identical blanks."""
    def pair(j):
        return block[j] is None, block[j], j

    inverse = sorted(range(len(block)), key=pair)
    assert all(pair(i) < pair(j) for i, j in zip(inverse, inverse[1:]))
    return [block[j] for j in inverse]


def route(order, r):
    """Check all three stages using only the slot indices of the transfer maps."""
    s = len(order)//r
    assert s*r == len(order) and r*r <= s and s % r == 0
    b = 2*s
    mid = [[] for _ in range(r)]
    target = [[] for _ in range(r)]
    for i in range(r):
        first = stable(list(order[i*s:(i+1)*s]) + [None] * s)
        assert first[s:] == [None] * s
        for j, x in enumerate(first[:s]):
            mid[i ^ (j % r)].append(x)
    for t, block in enumerate(mid):
        assert len(block) == s
        runs = [[] for _ in range(r)]
        # Elements are distinct ranks, including the original index in ties.
        for j, x in enumerate(block):
            runs[t ^ (x//s)].append(j)
        padded = block + [None] * s
        holes = iter(range(s, b))
        inverse = []
        for mask, run in enumerate(runs):
            length = b//r
            assert len(run) <= length
            slots = sorted(run, key=block.__getitem__) + [next(holes) for _ in range(length - len(run))]
            inverse.extend(slots)
            target[t ^ mask].extend(padded[j] for j in slots)
        assert sorted(inverse) == list(range(b))
        blank_inputs = [j for j in inverse if padded[j] is None]
        assert all(i < j for i, j in zip(blank_inputs, blank_inputs[1:]))
    for i, block in enumerate(target):
        assert len(block) == b
        assert stable(block) == list(range(i*s, (i+1)*s)) + [None] * s


def check_routes():
    cases = 0
    for order in permutations(range(8)):
        route(order, 2)
        cases += 1
    rng = Random(11)
    for r in (4, 8):
        items = list(range(r**3))
        for _ in range(40):
            rng.shuffle(items)
            route(items, r)
            cases += 1
    print("three-stage routes", cases)


def check_identity():
    examples = 0
    letters = set()
    for r, j in ((1, 3), (2, 4), (3, 6)):
        sets = list(map(frozenset, combinations(range(j), r)))
        for x, z, s, t in product(range(j), range(j), sets, sets):
            p = x in s and z in t and s-{x} == t-{z}
            q = z not in s and x not in t and s | {z} == t | {x}
            assert p ^ q == (x == z and s == t)
            letters.add((p, q))
            examples += 1
    assert len(letters) == 4
    for blocks in range(7):
        for values in product(letters, repeat=blocks):
            counts = [1]
            for p, q in values:
                counts = [(q & a) ^ (p & b) for a, b in zip(counts+[0], [0]+counts)]
            phi = sum(x for i, x in enumerate(counts) if 5*i >= 4*blocks) & 1
            psi = sum(x for i, x in enumerate(counts) if 5*i < 4*blocks) & 1
            assert phi ^ psi == all(p ^ q for p, q in values)

    r = 1 << 12
    j = r*r
    v = comb(j, r).bit_length()-1
    assert comb(j, r-1) <= 1 << (v-10)
    assert comb(j, r+1) <= 1 << (24+v-10)
    for t in range(1, 501):
        for p in range(t+1):
            if 5*p >= 4*t:
                assert 10*p - 24*(t-p) - t >= t
            else:
                assert 10*(t-p)-t >= t
    print("deletion and insertion", examples, "pairs, true code length", v)


def check_packed():
    rng = Random(42)
    cases = 0
    for j in (1, 2, 4, 8, 16, 32, 64):
        for mask in range(j):
            fields = [tuple(rng.getrandbits(1) for _ in range(rng.randrange(9)))
                      for _ in range(j)]
            flat = tuple(bit for f in fields for bit in f)
            ptr = [0]
            for f in fields:
                ptr.append(ptr[-1] + len(f))
            for length in (1 << t for t in range(j.bit_length())):
                for start in range(0, j, length):
                    lo = (start ^ mask) & -length
                    hi = lo + length
                    order = [i ^ mask for i in range(start, start+length)]
                    assert sorted(order) == list(range(lo, hi))
                    part = flat[ptr[lo]:ptr[hi]]
                    for x in order:
                        assert part[ptr[x]-ptr[lo]:ptr[x+1]-ptr[lo]] == fields[x]
                    cases += 1
    print("packed XOR intervals with zero widths", cases)


def check_colors():
    """Masks with different endpoints and self-loops in the grouping step."""
    rng = Random(122)
    cases = 0
    for d in (4, 8):
        m = 2*d*d
        width = (2*d).bit_length()-1
        omega = list(product(range(2*d), range(2*d), range(2)))
        assert len(omega) == 4*m
        assert comb(d, 2)*3*m//2 + d*(d-1)*5*m//4 + 2*d*m == 2*m*d*d
        assert d*(d-1)*2*m + 2*d*m == 2*m*d*d

        def linear(z, matrix):
            return sum((((z & row).bit_count() & 1) << j) for j, row in enumerate(matrix))

        def color(r, s, b, arg, c, matrix):
            return b ^ (((r ^ c) & (s ^ linear(2*arg+b, matrix))).bit_count() & 1)

        for loop in (False, True):
            for _ in range(90):
                c = rng.randrange(2*d)
                a = [rng.randrange(64) for _ in range(width)]
                other = c if loop else rng.randrange(2*d)
                b = a if loop else [rng.randrange(64) for _ in range(width)]
                dr, ds, db = rng.choice(omega)
                delta, z = rng.randrange(32), rng.randrange(32)
                if loop and dr == 0:
                    if ds == linear(2*delta+db, a):
                        ds ^= 1
                elif dr == c ^ other:
                    dr ^= 1
                freq = Counter((color(i, j, bit, z, c, a),
                                color(i ^ dr, j ^ ds, bit ^ db, z ^ delta, other, b))
                               for i, j, bit in omega)
                assert len(freq) == 4 and set(freq.values()) == {m}
                cases += 1
    print("balanced color-pair tables", cases)


def check_inclusion():
    counts = []
    for k in (2, 3):
        words = list(product(range(4), repeat=k))
        accepted = 0
        for x in words:
            ys = [y for y in words if all(j in x for j in y)]
            assert set(permutations(x)) <= set(ys)
            assert len(ys) == len(set(x))**k <= k**k
            accepted += len(ys)
        counts.append(accepted)
    # Independence of the auxiliary bits is essential for the product rule.
    for a, b in product(range(16), repeat=2):
        cross = sum(((a >> i) & 1) & ((b >> j) & 1)
                    for i, j in product(range(4), repeat=2))
        assert cross % 2 == (a.bit_count()*b.bit_count()) % 2
    print("list containment counts", counts, "parity products", 256)


def check_constants():
    eps, delta = Fraction(1, 1 << 264), Fraction(1, 1 << 85)
    kappa, lam = 1 << 267, Fraction(1, 1 << 272)
    theta, gamma = Fraction(1, 1 << 20), Fraction(1, 1 << 12)
    ell = 1 << 88
    assert kappa*eps >= 5 and lam < min(Fraction(1, 32), eps/64, Fraction(1, 8*kappa))
    assert 10*lam < eps/2 and 13*ell*eps < delta**2 and ell*delta > 3*(1+eps)
    assert 8*delta + 9*eps <= 9*delta and 13*9 < 256 and 256+2+2*259 < 1 << 12
    # Also check the looser bounds in the elementary counting variant.
    assert 13*19 < 256 and 256+2+12*259 < 1 << 12
    assert 30*(1 << 12) <= 1 << 17
    assert 48*(1 << 20) <= 1 << 26
    assert 10+24*(1+2*48*10) < 1 << 15
    assert (1 << 17)+(1 << 15)*(1 << 26) < 1 << 42
    assert 5*8*(1 << 42)*delta/gamma < theta/4
    # e < 3.  For p=1/q, q H_2(p) = log_2(q^q/(q-1)^(q-1)).
    assert 2*3**6*320**3*theta**2 < Fraction(1, 4)
    assert 2*3**6*10**3*gamma**2 < Fraction(1, 4)
    q = 1 << 12
    assert q**(2*q)*3**(q-1) < (q-1)**(2*(q-1))*4**(q-1)
    assert 24**10*10**480 < (9**9*2**9)**48
    print("constant margins OK")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    check_constants()
    check_splices()
    check_linearity()
    check_five_anchors()
    check_routes()
    check_identity()
    check_packed()
    check_colors()
    check_inclusion()
