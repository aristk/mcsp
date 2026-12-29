"""Direct checks of the common distribution in dense-mcsp.tex, Sections 4-5.

Python 3.9+, standard library only. This small row family is specified
explicitly. It tests conditioning, without instantiating the large condenser.
A vector is an integer with its first coordinate in the least significant bit.
"""

from collections import Counter
from fractions import Fraction as Q
from itertools import permutations, product


BITS = (0, 1)
PAIRS = range(4)
SHIFTS = tuple(product(BITS, repeat=2))


def dot(x, y):
    return bin(x & y).count("1") % 2


def times(rows, x):
    return sum(dot(row, x) << i for i, row in enumerate(rows))


def row_family():
    # Five invertible matrices, and one with each possible 1-dimensional
    # kernel. The latter have a zero second row.
    family = tuple(permutations((1, 2, 3), 2))[:-1] + ((1, 0), (2, 0), (3, 0))
    assert len(family) == 8
    for v in (1, 2, 3):
        assert sum(times(matrix, v) == 0 for matrix in family) == 1
    return family


def table(shift, seeds, data):
    # Evaluate each address directly, using columns of the row matrix.
    x = 0
    for j in BITS:
        for v in BITS:
            i = v ^ shift[j]
            column = sum(((a >> j) & 1) << b for b, a in enumerate(seeds[i]))
            x |= dot(column, data[i]) << (2*j + v)
    return x


def span(columns):
    space = {0}
    for x in columns:
        space.update([v ^ x for v in space])
    return space


def pivots(columns):
    result = []
    for i, x in enumerate(columns):
        if x not in span(columns[j] for j in result):
            result.append(i)
    return set(result)


def compress(block, matrix):
    # Compute F_i A_i^T by column addition, independently of table().
    x, y = block
    return [(x if a & 1 else 0) ^ (y if a & 2 else 0) for a in matrix]


def check_rows(columns, shift, family, q):
    """Test the quotient test before allowing access to the next seed."""
    marks = pivots(columns)
    assert len(marks) == q
    address = [[2*j + (v ^ shift[j]) for j in BITS] for v in BITS]
    blocks = [[columns[k] for k in row] for row in address]
    pending = [[columns[k] for k in row if k in marks] for row in address]
    balanced = all(len(b) <= 1 for b in pending)
    universe = set(range(1 << q))
    counts = Counter()

    def extend(i, old):
        if i == 2:
            assert span(old) == universe
            counts["certified"] += 1
            return
        excluding = old + (pending[1] if i == 0 else [])
        assert span(excluding + pending[i]) == universe
        orthogonal = [z for z in universe if not any(dot(z, v) for v in excluding)]
        image = {times(blocks[i], z) for z in orthogonal}
        assert len(image) == len(orthogonal) <= 2**len(pending[i])
        if balanced:
            assert len(image) <= 2
        # The image is fixed before we evaluate the current matrix.
        failures = 0
        for a in family:
            new = compress(blocks[i], a)
            actual = span(excluding + new) == universe
            injective = len({times(a, z) for z in image}) == len(image)
            assert actual == injective
            counts["steps"] += 1
            truncated = [columns[k] if k in marks else 0 for k in address[i]]
            if not actual and span(excluding + compress(truncated, a)) == universe:
                counts["false_mark_only"] += 1
            if actual:
                extend(i+1, old + new)
            else:
                failures += 1
                counts["first_failure"] += len(family)**(1-i)
        if balanced:
            assert failures == (len(image) == 2)

    extend(0, [])
    assert counts["first_failure"] + counts["certified"] == len(family)**2
    if balanced:
        assert counts["first_failure"] <= 2 * len(family)
    return counts


def exhaustive():
    family = row_family()
    samples = {
        (h, seeds): [table(h, seeds, y) for y in product(PAIRS, repeat=2)]
        for h in SHIFTS for seeds in product(family, repeat=2)
    }
    hist = Counter(x for words in samples.values() for x in words)
    total = sum(hist.values())
    assert total == 4096
    minima = []
    checked = 0
    report = Counter()
    for q in range(3):
        ratios = []
        # With one or two rows, nonzero distinct rows are independent.
        for rows in permutations(range(1, 16), q):
            columns = [times(rows, 1 << k) for k in range(4)]
            masses = Counter()
            for word, count in hist.items():
                masses[times(rows, word)] += count
            for b in range(1 << q):
                ratios.append(Q(masses[b] * (1 << q), total))
                checked += 1
            for h in SHIFTS:
                counts = check_rows(columns, h, family, q)
                report.update(counts)
                # Full rank may be recovered after an intermediate failure.
                direct = 0
                for seeds in product(family, repeat=2):
                    seen = Counter(times(rows, x) for x in samples[h, seeds])
                    rowcols = [
                        [columns[2*j + (v ^ h[j])] for j in BITS] for v in BITS
                    ]
                    image = span(compress(rowcols[0], seeds[0]) + compress(rowcols[1], seeds[1]))
                    assert set(seen) == image and set(seen.values()) == {16 // len(image)}
                    direct += len(image) == 1 << q
                assert counts["certified"] <= direct
        minima.append(min(ratios))
    assert checked == 871 and minima == [1, Q(7, 8), Q(49, 64)]
    assert (report["steps"], report["false_mark_only"]) == (57264, 1462)
    print(f"Checked {total} draws and {checked} systems including right-hand sides")
    print("Minimum mass ratios:", *minima)
    print(f"Checked {report['steps']} quotient tests, {report['false_mark_only']} false marked-only successes")


def parameters():
    """Exact boundary samples, using exponents in place of D-bit objects."""
    count = 0
    for w in (128, 129, 256, 401, 1024):
        for n in {2**w, max(2**128, 2**(w-1) + 1)}:
            for u in range(40, w+1):
                theta = Q(1, 2**u)
                log_b = w + 10*u
                log_m = n - log_b
                assert log_m >= 14*u + 40 and log_m >= max(log_b, 4*w)
                assert w * 2**110 <= n
                assert n - w - 23*u - 15 >= (11*w + 1).bit_length()
                assert 2**w < 2*n
                # Proportions of the ambient dimension in the rank lemma.
                kappa = 2 * theta**2
                groups = 2**(3*u+10)
                block = 2**(4*u)
                length = Q(1, 2**(5*u+12))
                small = kappa * length / 8
                projected = groups * small
                seed = groups * length / block * (5*u+12) + 64 * length
                assert groups * length == kappa / 8 and projected == theta**4 / 16
                assert seed / projected <= theta / 2
                assert kappa**2 * length / (8 * block) == Q(1, 2**(13*u+13))
                assert small * 2**(13*u+14) == 2**(6*u)
                final = 32 * kappa
                assert final <= theta / 2 and 2*u*final <= theta/2
                # Preparation and decoding of both address banks.
                low = 2**(2*w)
                ell = n - 3*w - 5
                buckets = (low + ell - 1) // ell
                assert 2*ell >= n and buckets*n <= 3*low
                assert 64*n <= theta * 2**log_b * low
                unit = Q(1, ell) + Q(2, low)
                assert log_b * unit <= 1 and Q(n, low) <= theta
                assert 2**(7*u+50) + 8 <= 2**(9*u)
                # Difference is affine in sigma. Check both endpoints.
                delta = Q(3*w+5, n)
                for sigma in (delta + 8*theta, Q(1)):
                    assert (sigma - delta - 4*theta) * unit * n <= sigma - 2*theta
                count += 1
    assert count == 3397
    print(f"Checked {count} boundary triples (n, w, u) with exact arithmetic")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    exhaustive()
    parameters()
