"""Exact finite checks for Element Distinctness (§1) and integer votes (§2)."""

from itertools import combinations, product


def check_distinctness():
    cases = 0
    for log_m in (1, 2):
        m, width = 2**log_m, 2*log_m
        words = range(2**width)
        pairs = list(combinations(range(m), 2))
        tests = len(pairs)
        assert tests == m * (m - 1) // 2
        unequal = {}
        for x, y in product(words, repeat=2):
            bits = [((x >> i) & 1) ^ ((y >> i) & 1) for i in range(width)]
            gates = len(bits)
            while len(bits) > 1:
                bits.append(bits.pop() | bits.pop())
                gates += 1
            assert gates == 4*log_m - 1
            unequal[x, y] = bits[0]
        # A uniform draw from the pair tests and M-1 constant zeros.
        draws = 2*tests - 1
        for xs in product(words, repeat=m):
            distinct = len(set(xs)) == m
            accepting = sum(unequal[xs[i], xs[j]] for i, j in pairs)
            assert (2*accepting > draws) == distinct
            correct = accepting if distinct else draws - accepting
            assert 2*correct >= draws + 1
            assert (correct == tests) == (len(set(xs)) >= m - 1)
            cases += 1
    print(f"Element Distinctness OK for all {cases} lists at m=2,4")


def check_sampler():
    cases = 0
    for n in range(5):
        for weights in product(range(-2, 3), repeat=n):
            total = sum(map(abs, weights))
            offset = sum(-a for a in weights if a < 0)
            for threshold in range(-total - 2, total + 3):
                cut = min(total + 1, max(0, threshold + offset))
                ones, zeros = total + 1 - cut, cut
                denominator = 2 * total + 1
                assert min(ones, zeros) >= 0
                assert ones + zeros + total == denominator
                for outputs in product((0, 1), repeat=n):
                    score = sum(a * b for a, b in zip(weights, outputs))
                    shifted = sum(abs(a) * (b ^ (a < 0))
                                  for a, b in zip(weights, outputs))
                    assert shifted == score + offset
                    accepting = ones + shifted
                    correct = accepting if score >= threshold else denominator - accepting
                    assert correct >= total + 1
                    assert 2 * correct >= denominator + 1
                    cases += 1
    print(f"Sampler OK for {cases} cases with 0..4 tests, including constant votes")


def check_slack():
    cases = 0
    for k in range(128, 513):
        for n in (2**k, 2**k + 1, 2**(k+1) - 1):
            w = (n - 1).bit_length()
            v = (w - 1).bit_length()
            assert 2**(w-1) < n <= 2**w
            assert 16*v <= w
            assert 2*w - 9*v - 145 >= 1
            assert (w - 45) * 2**w - 73 * n >= 2**w
            assert 41 + 24*w <= n
            assert (3*w + 5) * 2**w + 8*n < n * 2**w
            assert 2**(23*w+16) * n <= 2**39 * n**24
            cases += 1
    print(f"Slack OK for {cases} samples around powers of two")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O so assertions are active")
    check_distinctness()
    check_sampler()
    check_slack()
