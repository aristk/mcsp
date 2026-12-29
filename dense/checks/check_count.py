"""Check the stack encodings and constants for thresholds above D/n.

Python 3.9+, standard library only. Codes list instructions in postorder.
The permanent index of a gate is its completion number. An input may be
negated at a gate by its mask. The root has a separate output phase.
"""

from fractions import Fraction as Q
from itertools import combinations, product
from math import factorial

from check_accurate import GAIN, N_MIN


XOR = 4


def gate(mask, x, y, full):
    if mask == XOR:
        return x ^ y
    return (x ^ (full if mask & 1 else 0)) & (y ^ (full if mask & 2 else 0))


def encode(graph, n, turns):
    done = {}
    code = []

    def visit(i):
        if i < n or i in done:
            code.append(("push", i if i < n else done[i]))
            return
        op, x, y = graph[i-n]
        if (turns >> (i-n)) & 1:
            x, y = y, x
            if op != XOR:
                op = (op >> 1) | ((op & 1) << 1)
        visit(x)
        visit(y)
        code.append(("op", op))
        done[i] = n + len(done)

    visit(n + len(graph) - 1)
    return tuple(code)


def decode(code, inputs, full):
    values = inputs.copy()
    stack = []
    pushes = 0
    for cmd, val in code:
        if cmd == "push":
            # The two constants of the upper bound are unnecessary here.
            assert 0 <= val < len(values) <= len(inputs) + pushes
            stack.append(values[val])
            pushes += 1
        else:
            assert cmd == "op" and 0 <= val <= XOR and len(stack) >= 2
            right, left = stack.pop(), stack.pop()
            values.append(gate(val, left, right, full))
            stack.append(values[-1])
    assert len(stack) == 1 and pushes == len(values) - len(inputs) + 1
    return stack[0]


def check_graphs():
    checked = 0
    families, programs = set(), set()
    for n in (2, 3):
        inputs = [sum(((v >> i) & 1) << v for v in range(1 << n)) for i in range(n)]
        full = (1 << (1 << n)) - 1
        for k in (1, 2, 3):
            options = [
                [(op, i, j) for op in range(5) for i, j in combinations(range(n+a), 2)]
                for a in range(k)
            ]
            for graph in product(*options):
                used = {x for _, i, j in graph for x in (i, j)}
                if not set(range(n, n+k-1)) <= used:
                    continue
                values = inputs.copy()
                for op, i, j in graph:
                    new = gate(op, values[i], values[j], full)
                    if new in (0, full) or new in values or (full ^ new) in values:
                        break
                    values.append(new)
                if len(values) != n+k:
                    continue
                checked += 1
                codes = frozenset(encode(graph, n, turns) for turns in range(1 << k))
                assert len(codes) == 1 << k
                # Different topological numberings of the same graph may
                # coincide. Two different program families must be disjoint.
                if (n, codes) in families:
                    continue
                families.add((n, codes))
                for code in codes:
                    assert (n, code) not in programs
                    programs.add((n, code))
                    assert decode(code, inputs, full) == values[-1]
    assert (checked, len(families), len(programs)) == (2539, 2188, 16700)
    print(f"Checked {checked} graph descriptions, {len(families)} families "
          f"and {len(programs)} distinct ordered programs")


def check_constants():
    # log2(10/e) < 1.8795 and each of the two remaining losses is < 0.0001.
    assert sum(Q(1, factorial(j)) for j in range(8)) > Q(2718, 1000)
    assert Q(10000, 2718)**2000 < 2**3759
    assert Q(18795, 10000) + 2*Q(1, 10000) < Q(188, 100)
    assert Q(4, 2**110) < Q(1, 10000)
    # D >= n^6 gives 2 n^2 / (D/(2n)) <= 4/n^3.
    assert Q(4, N_MIN**3) < Q(1, 10000)
    # Apply the tradeoff of Theorem 14 at each tabulated error in Corollary 17.
    rarity = 2 - Q("1.88")
    assert Q(32**2 * 129**2, N_MIN) < rarity == Q("0.12")
    assert 32*GAIN - Q("10.7") > Q("0.063")
    assert 128*GAIN - Q("10.7") > Q("32.35")
    assert GAIN**2 * rarity > (Q("0.1165") + Q(11, 2**55))**2
    print("Verified log2(10/e) < 1.8795 and all three gains in Corollary 17")


def check_rectangle_coefficient():
    # Machin's identity with alternating lower and upper truncations.
    def arc(q, terms):
        return sum(Q((-1)**j, (2*j+1)*q**(2*j+1)) for j in range(terms))

    pi_lo = Q("3.14159")
    assert 16*arc(5, 6) - 4*arc(239, 3) > pi_lo
    x = pi_lo/(3*Q("3.5624"))
    assert 0 < x < 1 and Q("1.414213")**2 < 2
    assert 1-x*x/2+x**4/24 < (1+2*Q("1.414213"))/4
    print("Gaussian circuit coefficient exceeds 4.5624")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    check_graphs()
    check_rectangle_coefficient()
    check_constants()
