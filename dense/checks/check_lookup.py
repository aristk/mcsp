"""Small bit-parallel checks of the multi-output lookup in Section 5.5.

These scaled instances build the row decoder and masks, then test wiring,
sharing and costs of the data-dependent gates. No randomness is required
of the table in the construction.
"""
from collections import Counter, defaultdict
from fractions import Fraction as Q
from itertools import product
from random import Random


N0 = 2**128
SMALL = Q(1, 2**110)


def check_constants():
    # w^2/n <= (log2 n+1)^2/n decreases. v <= w/16 for w >= 128.
    assert Q(129**2, N0) < SMALL and Q(9, 16) + Q(145, 128) < 2
    assert 3 + Q(1, 16) + Q(6, 128) + Q("1.4")/128 < 4
    assert 20*SMALL/(1-4*SMALL) < Q("0.01")
    assert 6 + Q("1.4") + 2 + Q("0.5") + Q("0.01") < 10
    assert Q(16, 64*128) + Q(1, 8) + Q(6, N0**8) < 1
    assert 35*SMALL < Q(1, 2) and N0//2 > 3
    assert 2**51 < N0**2
    # The refinement leaves at least one full gate for the sampler in vote.md.
    assert 2*128-9*8-145 >= 1
    print("Uniform bounds for preparation, rounding and the inner circuit checked")


def boundary_examples():
    # Normalize by D. This uses the exact integer rounding at both block boundaries.
    ns = {2**128}
    for power in (128, 129, 130, 191, 255, 256, 257, 511, 512, 513, 1024, 2048):
        for step in (-1, 0, 1):
            n = 2**power + step
            if n >= N0:
                ns.add(n)
    for n in sorted(ns):
        w = (n-1).bit_length()
        v = (w-1).bit_length()
        L, W, B = 2**w, 2**v, 2**(11*w)
        p, total = 3*L-2, 4*L-2*w-4
        a = n-2*w-v-6
        b, s = a-2*w, a+w
        f, g = p*(a+b)-2*total, p*s-total
        q = B//(W*f)
        late = (B-q*f+g-1)//g
        masks = (2*w+1)*(3*n+w+3)+q+late
        assert masks <= 2*B and 2*B + B*masks <= B**3
        assert b > w and w >= 16*v and total*5 < 7*p
        assert Q(q*p, 2*B) >= Q(1, 8*n*W) >= Q(6, 64*L*W)
        assert Q(n*((2*p+1)*q+(p+1)*late), B) < 1+Q(w+v+10, n)
        assert 11*w - (9*w+9*v+145) >= 1
    assert len(ns) == 35
    print("Dyadic boundary examples:", len(ns))


def layout(h):
    """The first level comprises data leaves. The other levels have two controls per node."""
    levels = {(0, 0): 2**h}
    for i in range(1, h + 1):
        for side in (0, 1):
            levels[i, side] = 2 ** (h - i)
    return levels


def variables(levels):
    return [(g, j) for g, count in levels.items() for j in range(count)]


def forced(g, target, j):
    """Uniform value for a class other than the class of the selected variable."""
    i, side = g
    k, _ = target
    assert g != target
    if i < k:
        return 1
    if i == k:
        return 0
    return int(side == ((j >> (i - k - 1)) & 1))


def formula(h, data):
    """One word holds the signals for all the rows in parallel."""
    row = data[0, 0]
    for i in range(1, h + 1):
        row = [(x & a) | (y & b) for x, y, a, b in
               zip(row[::2], row[1::2], data[i, 0], data[i, 1])]
    assert len(row) == 1
    return row[0]


def check_selectors(h):
    """Fix all other classes. Vary the whole selected class exhaustively."""
    levels = layout(h)
    checks = 0
    for target, width in levels.items():
        all_bits = (1 << (1 << width)) - 1
        table = []
        for j in range(width):
            stride = 1 << j
            table.append(all_bits // ((1 << stride) + 1) << stride)
        for j in range(width):
            inputs = {g: [all_bits * forced(g, target, j)] * count
                      for g, count in levels.items() if g != target}
            inputs[target] = table
            assert formula(h, inputs) == table[j]
            checks += 1 << width
    return checks


def length(levels, x):
    return sum(count * (x - g[0]) for g, count in levels.items())


def slots(levels, x):
    pos = 0
    for g, j in variables(levels):
        width = x - g[0]
        yield g, j, pos, width
        pos += width


class RowMasks:
    """Build a prefix decoder and pay for every requested union of rows."""

    def __init__(self, nrows):
        assert nrows >= 2
        self.valid = (1 << nrows) - 1
        rows = [self.valid]
        self.decoder = 1  # constant true on the empty prefix
        for i in reversed(range((nrows - 1).bit_length())):
            bit = sum(1 << j for j in range(nrows) if (j >> i) & 1)
            children = []
            for prefix in rows:
                # The scaled tests may omit the last addresses. At a unary
                # node the valid rows already have the required prefix.
                zero, one = prefix & ~bit, prefix & bit
                if zero and one:
                    children.extend((zero, one))
                    self.decoder += 2  # x AND (NOT y), x AND y
                else:
                    children.append(prefix)
            rows = children
        assert rows == [1 << j for j in range(nrows)]
        assert self.decoder < 2*nrows
        self.rows = rows
        self.count = self.gates = 0

    def mask(self, wanted):
        """One OR per row after the first, or one constant for an empty set."""
        assert wanted == (wanted & self.valid)
        value, remaining = 0, wanted
        self.count += 1
        self.gates += int(not wanted)
        while remaining:
            flag = remaining & -remaining
            self.gates += int(bool(value))
            value |= self.rows[flag.bit_length() - 1]
            remaining ^= flag
        assert value == wanted
        return value


def dictionary(levels, x, starts, nrows, tail=0, suffix=False, bank=None):
    """Return all words on the specified blocks. Elsewhere the signals are zero."""
    result = {}
    valid = (1 << nrows) - 1
    for g in levels:
        count = tail if suffix else x - g[0] - tail
        assert count >= 0
        base = 0
        masks = [0] * count
        for t, j, pos, width in slots(levels, x):
            if t == g:
                off = width - tail if suffix else 0
                masks = [mask | (1 << (pos + off + k)) for k, mask in enumerate(masks)]
            elif not suffix and forced(g, t, j):
                base |= ((1 << width) - 1) << pos

        def repeated(signal):
            desired = sum(signal << i for i in starts) & valid
            return bank.mask(desired) if bank is not None else desired

        # A suffix has no constant part. Its zero word costs at most one
        # gate in the word budget, which allows one gate per label.
        result[g, 0] = 0 if suffix else repeated(base)
        masks = list(map(repeated, masks))
        for word in range(1, 1 << count):
            bit = word & -word
            result[g, word] = result[g, word - bit] ^ masks[bit.bit_length() - 1]
    return result


def read(col, start, levels, x):
    return {(g, j): (col >> (start + pos)) & ((1 << width) - 1)
            for g, j, pos, width in slots(levels, x)}


def adversarial(cols, first, levels, a, L):
    """Waste L-1 occurrences of every nonzero left label, with the rest on zero."""
    freq = Counter()
    for c, start in product(range(len(cols)), first):
        for g, j, pos, width in slots(levels, a):
            word = 1 + freq[g] // (L - 1)
            freq[g] += 1
            if word >= 1 << width:
                word = 0
            cols[c] &= ~(((1 << width) - 1) << (start + pos))
            cols[c] |= word << (start + pos)
    return cols


def check_table(h, a, b, q, last, family, rng):
    levels = layout(h)
    keys = variables(levels)
    L, p, s = 2**h, len(keys), a + h
    width_a, width_b, width_s = (length(levels, x) for x in (a, b, s))
    block = width_a + width_b
    end = q * block
    nrows = end + 2 * width_s + last
    first = list(range(0, end, block))
    second = list(range(end, nrows, width_s))
    valid = (1 << nrows) - 1
    early_mask = (1 << end) - 1
    late_mask = valid ^ early_mask

    bank = RowMasks(nrows)
    A = dictionary(levels, a, first, nrows, bank=bank)
    B = dictionary(levels, b, [i + width_a for i in first], nrows, bank=bank)
    prefix = dictionary(levels, s, second, nrows, h, bank=bank)
    suffix = dictionary(levels, s, second, nrows, h, True, bank=bank)
    blocks = {}
    for start in first + second:
        size = block if start < end else width_s
        blocks[start] = bank.mask((((1 << size) - 1) << start) & valid)
    assert bank.count == len(blocks) + sum(2*a + b + h + 3 - 3*i for i, _ in levels)
    assert bank.count <= 2*nrows and bank.gates <= nrows*bank.count
    assert bank.decoder + bank.gates <= nrows**3
    # The unpaired dictionary is a reference for the test only.
    expected = dictionary(levels, s, second, nrows)
    assert len(A) == len(prefix) and len(expected) == L * len(A)
    assert len(suffix) == L * len(levels)
    assert p == 3 * L - 2
    d = (2 * L * len(A) + q*p - 1) // (q*p)
    cols = [rng.getrandbits(nrows) for _ in range(d)]
    if family == "zero":
        cols = [0] * d
    elif family == "one":
        cols = [valid] * d
    elif family == "skew":
        adversarial(cols, first, levels, a, L)
    elif family == "repeated":
        cols = [cols[0]] * d
    elif family == "sparse":
        cols = [1 << rng.randrange(nrows) for _ in range(d)]
    else:
        assert family == "random"

    bins = defaultdict(list)
    for c, start in product(range(d), first):
        left = read(cols[c], start, levels, a)
        right = read(cols[c], start + width_a, levels, b)
        for g, j in keys:
            bins[g, left[g, j]].append(((c, start, g, j), (g, right[g, j])))
    batches = [(k, bucket[i:i+L]) for k, bucket in bins.items()
               for i in range(0, len(bucket) - L + 1, L)]
    assert len(batches) >= len(prefix)
    if family == "skew":
        waste = sum(len(bucket) % L for bucket in bins.values())
        assert waste >= (len(A) - len(levels)) * (L - 1)

    # Every wire seen later in the wide dictionary is a pair gate paid for here.
    pairs, wide, right_copies = {}, {}, {}
    for (left_key, batch), ((dest, head), head_value) in zip(batches, prefix.items()):
        left_wire = A[left_key] ^ head_value
        for word, (key, right_key) in enumerate(batch):
            duplicate = right_key, dest, word
            if duplicate not in right_copies:
                right_copies[duplicate] = B[right_key] ^ suffix[dest, word]
            pairs[key] = left_wire ^ right_copies[duplicate]
            combined = dest, head | (word << (a - dest[0]))
            assert pairs[key] & late_mask == expected[combined]
            wide[combined] = pairs[key]
    assert len(right_copies) <= len(B) * len(levels) * L
    assert wide.keys() == expected.keys()
    for left_key, bucket in bins.items():
        for key, right_key in bucket:
            if key not in pairs:
                pairs[key] = A[left_key] ^ B[right_key]
    assert len(pairs) == d * q * p

    gates = len(pairs)
    for c, target in enumerate(cols):
        out = 0
        for start in first + second:
            args = defaultdict(list)
            if start < end:
                for g, j in keys:
                    args[g].append(pairs[c, start, g, j])
            else:
                for (g, j), word in read(target, start, levels, s).items():
                    args[g].append(wide[g, word])
            out |= formula(h, args) & blocks[start]
            gates += p - 1 + 1 + int(start != 0)
        assert out == target
    assert gates == d * ((2*p + 1)*q + (p + 1)*len(second) - 1)
    return nrows * d, len(wide), gates, bank.count, bank.decoder, bank.gates


def main():
    if not __debug__:
        raise RuntimeError("Enable assertions")
    check_constants()
    boundary_examples()
    rng = Random(29012026)
    counts = [0] * 6
    cases = selector_cases = 0
    for h in range(1, 5):
        selector_cases += check_selectors(h)
        a, b = h + 2, h + 1
        width = length(layout(h), a + h)
        for q, last, family in product((1, 2, 5), (0, 1, width//2, width-1),
                                       ("zero", "one", "skew", "repeated", "random", "sparse")):
            stats = check_table(h, a, b, q, last, family, rng)
            counts = [x+y for x, y in zip(counts, stats)]
            cases += 1
    assert selector_cases == 1_055_112 and cases == 288
    assert counts[:3] == [10_797_702, 276_480, 2_012_148]
    assert counts[3:] == [26_904, 454_872, 1_290_528]
    print("Selector assignments:", selector_cases)
    print("Tables:", cases, "output bits:", counts[0])
    print("Reused pair wires:", counts[1], "gates after preparation:", counts[2])
    print("Masks:", counts[3], "decoder gates:", counts[4], "mask gates:", counts[5])


if __name__ == "__main__":
    main()
