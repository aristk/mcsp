"""Exact checks for Theorem 14 and the adaptive change of measure.

Python 3.9+, standard library only. The local bounds start at the correction
losses in Appendix A. This script checks their numerical consequences.
"""

from collections import Counter
from fractions import Fraction as Q
from itertools import product
from math import comb

Z_MAX = Q(3, 100)
L9 = sum(Q(2, (2*j+1)*3**(2*j+1)) for j in range(10))
N_MIN = 2**128
GAIN = Q("0.33635")

# sigma, tau, lambda, z, lower bounds on entropy slack, d*sigma-a, final c.
ROWS = (
    ("0.9996728", "0.99967281", "0.00032719", "0.021300135",
     "2.83e-11", "3.003132439", "3.00313243"),
    ("0.99974778", "0.99974779", "0.00025221", "0.0187",
     "1.09e-8", "3.003061994", "3.00306199"),
    ("0.99935", "0.999351", "0.000649", "0.03",
     "1.11e-7", "3.002741454", "3.00274145"),
)


def parameters(z):
    """Return p, kappa, beta, a, d as exact rationals."""
    p = (1+z)/2
    r = 1+1/p
    b = z/(2+3*p)
    a = (3-b/p)/p
    d = a+3+b
    assert a*p+(r-1)*b == 3 and b*(1+(2+r)*p) == z
    return p, r, b, a, d


def bernstein(fn):
    """Certify a dictionary of degree <= 4 polynomials on [0, Z_MAX]."""
    # Recover exact Bernstein coefficients of degree four.
    # The denominator p^2(2+3p) has already been cleared in fn.
    def row(t):
        return [comb(4, i)*t**i*(1-t)**(4-i) for i in range(5)]
    points = [Q(j, 4) for j in range(5)]
    data = [fn(t*Z_MAX) for t in points]
    keys = list(data[0])
    rows = [row(t)+[values[k] for k in keys] for t, values in zip(points, data)]
    for i in range(5):
        v = rows[i][i]
        rows[i] = [x/v for x in rows[i]]
        for j in range(5):
            if j != i:
                c = rows[j][i]
                rows[j] = [x-c*y for x, y in zip(rows[j], rows[i])]
    for k, name in enumerate(keys, 5):
        coeff = [line[k] for line in rows]
        assert min(coeff) >= 0, (name, coeff)
    for t in [Q(1, 7), Q(4, 5), Q(9, 10)]:
        check = fn(t*Z_MAX)
        weights = row(t)
        for k, name in enumerate(keys, 5):
            assert sum(v*line[k] for line, v in zip(rows, weights)) == check[name], name
    return [name for k, name in enumerate(keys, 5) if all(line[k] == 0 for line in rows)]


def margins(z):
    """Appendix A, with r = kappa and b = beta. Clear p^2(2+3p)."""
    p, r, b, a, d = parameters(z)
    p8 = (1+Q(8, 5)*z)/2
    p9 = (1+Q(5, 4)*z)/2
    budget = (2+r)*p
    # When P loses its last read, both products block on the same answer.
    gain_block, gain_pass = 2*r - 1, -2
    loss_block = 2 + (r+1) - gain_block
    loss_pass = 1 - gain_pass
    assert (loss_block, loss_pass) == (4-r, 3)
    unused_gain = p*gain_block + (1-p)*gain_pass
    assert unused_gain == 3*p
    assert p*loss_block + (1-p)*loss_pass == (r+3)*p + (1-p) - unused_gain == 2
    tests = {
        "a": a-Q("5.79"),
        "beta": Q(".0085")-b,
        "d": 9-d,
        "premium": r-Q("2.94"),
        "cutoff": 101*(1-b)-100,
        "ordinary": 1-(3+r)*b,
        "minimality": 1-26*b,
        "one private": r-2,
        "all private, adverse": (1-p)*(2*r-3)-2*p,
        "all private, same row": 2*r-4,
        "A4 private": a+a*p+r*b-d,
        "A4 four": a+4*(1-3*b)-d,
        "A4 extra half": a+Q(7, 2)*(1-5*b)-d,
        "A5 singleton G": r-2,
        "A5 singleton G branching": 2*r-2-2,
        "A5 pair singleton": 2*r-2-3,
        "A5 pair branching": 3*r-4-3,
        "A5 pair G singleton": 2*r-2-2,
        "A5 pair G branching": 3*r-4-2,
        "A6 shared": 3*a/2+2-2*b-d,
        "A6 two": 2*r-2-2,
        "A6 last member branches": (r-2)+(2*r-2)-2,
        "A6 three": 3*(r-2)-2,
        "A7 base": a+2+2*p-budget*b-d,
        "A7 shared allowance": budget-3*p,
        "A7 table first": 2-(3-r),
        "A7 table second": 2*p-1,
        "A7 table third": 2*p-(4-r)*p-(1-p),
        "A7 feeds B": r*p-(4-r)*p-2*(1-p),
        "A7 no edge": (1-p)*(2*r-4)-2*(2*p-1)-p,
        "A7 unused": unused_gain-Q(3, 2),
        "A7 sums": 1-p,
        "A7 path": a+Q(7, 2)-29*b-d,
        "A8 second": a*(p8-p)-5*b,
        "A8 total": 3*a+6+(r-3)*b+a*p8-3*d,
        "A9 several private sums": 2*r-1-(r+1),
        "A9 first block": a+3-4*b+a/2-d,
        "A9 ordinary": a+3-4*b+1-4*b-d,
        "A9 private": a+3-b+a+a*p9+r*b-2*d,
        "A9 fixed": a+3-b+a-d,
        "A9 path": 2*a-24*b-d,
        "A9 iii name": p*(2*r-1)-(1-p)-1,
        "A9 iii single": p*(2*r-1)-2*(1-p)-1,
        "A9 iii branching": p*(2*r-3)-(1-p)-1,
        "A9 iv k=1": r/2-1,
        "A9 iv k>=2": r-1-1,
        "A7 table first block": budget-2*p-r*p,
        "A7 both sums": budget-2*p-(r+1)*p+1,
        "A9 first read": 1-(r+1)*b - 2*b,
    }
    # A.7: with no branching product, two gates replace three.
    # A possible surcharge on the pass rules out a detachment loss on the block.
    for m, e in product((1, 2), (0, 1)):
        loss = p*(4-(r-1)*m-2*e)+(1-p)*(m+e)
        assert loss == (4-m)*p-(3*p-1)*e
        tests[f"A7 shared m={m} e={e}"] = 3*p-loss
    # A.9(v): the same A.2 row applies twice. Minimize at b=r+1, k=1.
    for label, t, target in [("fair", Q(1, 2), r-1), ("biased", p, Q(2))]:
        for block, passed in [(1, 1), (1, 2), (3, 1)]:
            gain = r+1+t*(r-block)-(1-t)*(passed+r)
            tests[f"A9 v {label} {block},{passed}"] = gain-target
    scale = p*p*(2+3*p)
    return {k: scale*v for k, v in tests.items()}


def information():
    # I(c*z)/I(z) <= c^2/(1-(.03c)^2). Check both possible step lengths.
    for factor, count in [(Q(8, 5), 3), (Q(5, 4), 2)]:
        assert factor**2 < count*(1-(Q(".03")*factor)**2)
    assert (1-Q(".048"))**8 > Q(1, 2) and (1+Q(".048"))**8 < 2
    # |Z_i| <= 2/8 and I(z)*j_i <= 2/8, so Var(X_i | past) <= 1/4.
    assert (2*Q(1, 8)+2*Q(1, 8))**2 == Q(1, 4)
    print("Information budgets and centered increment variance checked")


def entropy_upper(z):
    return (z*z/2 + z**4/(12*(1-z*z))) / L9


def check_constants():
    assert parameters(Z_MAX)[2] == Q(6, 709)
    equalities = bernstein(margins)
    assert set(equalities) == {"A4 private", "A7 base", "A7 shared m=1 e=0", "A7 table third",
                               "A7 feeds B", "A7 table first block", "A9 iii branching",
                               "A9 v fair 3,1", "A9 v biased 3,1"}
    # Nonzero margins are positive in the interior. Check the included endpoint too.
    at_max = margins(Z_MAX)
    assert all(v > 0 for key, v in at_max.items() if key not in equalities)
    print(len(margins(Q(0))), "local comparisons on 0 < z <= 3/100, including",
          len(equalities), "identities")
    loss = Q(30, 2**110) + Q(140, N_MIN)
    assert loss < Q("1e-9")
    for row in ROWS:
        sigma, tau, rate, z, margin, limit, claim = map(Q, row)
        assert Q(1, 2) <= sigma <= tau <= 1 and rate == 1-tau
        assert 0 < z <= Z_MAX
        _, _, _, a, d = parameters(z)
        slack = rate-sigma*entropy_upper(z)
        assert slack > margin > Q(1, N_MIN**2)
        assert d*sigma-a > limit > claim+loss
        # The coarse 0.6931 would fail on each of the first two rows.
        if z < Z_MAX:
            assert rate < sigma*entropy_upper(z)*L9/Q(".6931")
        print(f"sigma={row[0]}, tau={row[1]}: slack > {row[4]}, size/D > {row[6]}")
    assert Q("0.000649")*4002603 < Q(5201, 2)


def check_tradeoff():
    # 2^(n/3) >= 200*n^2 at the cutoff and under each increment of n.
    assert N_MIN >= 3*(8+2*128) and (1+Q(1, N_MIN))**6 < 2
    assert 2*Q(1, 200) == Q(".01")
    # (log2(n)+1)^2/n decreases. This bounds w^2/n and t=w/n.
    small = Q(1, 2**110)
    assert Q(129**2, N_MIN) < small
    assert 32**2*small < Q("0.12") < 128-9
    # h = lambda^2/2 + 2/n^2, h/lambda <= t/2 + 2/(32*w)^2.
    assert small/2+Q(2, (32*128)**2) < Q(1, 128**2)
    assert 2*small < Z_MAX**2 and 9*2*small < Q(".0001")**2
    assert 1/(3*(1-2*small)) < Q(1, 2)
    assert L9 > Q("0.6931")
    assert 8*Q("0.6931")*(1-Q(1, 128**2)) > (Q("7.0001")*GAIN)**2
    assert 9*(1+Q(1, 16)+Q("16.01")/128) < Q("10.7")
    assert GAIN**2*Q(119, 128) > (Q("0.3243")+Q(11, 2**55))**2
    print("Transfer margin 1/n^2, tradeoff from (32w/n)^2, endpoint 0.3243 sqrt(log2(n)/n)")


def check_measure(z, h=7):
    """Compare step recursion with individual coin likelihoods on a stopped tree."""
    y8, y9 = Q(8, 5)*z, Q(5, 4)*z
    half = Q(1, 2)

    def stop(path):
        return len(path) >= h-1 or path[-3:] == (1, 1, 0)

    def mode(path):
        if not path:
            return "A8"  # second question on a pass only
        if len(path) == 1:
            return "A9"  # second question on both answers
        if len(path) == 2:
            return "A9 one"  # the other branch has a fixed name
        return "fair" if sum(path) % 2 else "biased"

    seen = set()
    actual, fair, expected = Counter(), Counter(), {}

    def visit(path, mass):
        if stop(path):
            expected[path] = mass
            return
        kind = mode(path)
        seen.add(kind)
        for bit in (0, 1):
            child = path + (bit,)
            if kind in ("fair", "biased"):
                bias = z if kind == "biased" else 0
                visit(child, mass*half*(1+bias*(1-2*bit)))
            elif (kind == "A8" and bit == 0) or (kind == "A9 one" and bit == 1):
                visit(child, mass*half)
            else:
                y = y8 if kind == "A8" else y9
                visit(child+(0,), mass*(1+y)/4)
                visit(child+(1,), mass*(1-y)/4)

    visit((), Q(1))
    assert seen == {"A8", "A9", "A9 one", "fair", "biased"}
    for tape in product((0, 1), repeat=h):
        path, ratio = (), Q(1)
        while not stop(path):
            kind = mode(path)
            bit = tape[len(path)]
            path += (bit,)
            if kind == "biased":
                ratio *= 1-z if bit else 1+z
            if (kind, bit) in {("A8", 1), ("A9 one", 0), ("A9", 0), ("A9", 1)}:
                y = y8 if kind == "A8" else y9
                bit = tape[len(path)]
                path += (bit,)
                ratio *= 1-y if bit else 1+y
        actual[path] += ratio/2**h
        fair[path] += Q(1, 2**h)
    assert all(v == Q(1, 2**len(path)) for path, v in fair.items())
    assert actual == expected and sum(actual.values()) == 1
    print(f"z={z}: path likelihoods on {2**h} fair tapes and {len(actual)} stopping cells agree")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    check_constants()
    check_tradeoff()
    information()
    for row in ROWS:
        check_measure(Q(row[3]))
