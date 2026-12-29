"""Finite checks for Appendix A of dense-mcsp.tex.

Recompute affine elimination, values of surviving wires and the corrected
prices. Examples exercise local comparisons. They are not assumed minimal.
Python 3.9+, standard library only.
"""

from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, product

from check_accurate import bernstein, parameters

from check_split import (
    ALL, N, BITS, Plan, attach, base, census, evaluate, flip, form, operands, read,
    replace_wire, setup,
)

PHASES = (0, 1, 2, 4, 8, 15)


def population(x):
    return bin(x).count("1")


def row_space(rows):
    space = {0}
    for v in rows:
        space.update([x ^ v for x in space])
    return space


def support(equations):
    result = ALL
    for row in equations:
        result &= ALL ^ form(row)
    return result


def equations():
    candidates = [m for m in range(1 << N) if population(m) == 3]
    column_mask = (1 << N) - 1
    restrictions = [z for z in range(1, 1 << N) if population(z) in (1, 2)]
    settings = {}
    for z in restrictions:
        settings[z] = []
        for v in range(1 << N):
            if v & ~z:
                continue
            cell = support([1 << i | ((v >> i) & 1) << N for i in range(N) if (z >> i) & 1])
            settings[z].append((v, cell))
    systems, tested = 0, 0
    # Minimum dual weight at least three. Already no four independent
    # rows satisfy the condition, so no larger allowed system exists.
    for size in range(5):
        for basis in combinations(candidates, size):
            space = row_space(basis)
            if len(space) < 1 << size or min(map(population, space - {0}), default=3) < 3:
                continue
            assert size < 4
            for values in product(BITS, repeat=size):
                original = [row | value << N for row, value in zip(basis, values)]
                accepted = support(original)
                assert population(accepted) == 1 << (N - size)
                systems += 1
                for fixed in restrictions:
                    affected = sum(bool(row & fixed) for row in basis)
                    for bits, cell in settings[fixed]:
                        # In a packed equation the offset is the highest bit.
                        rows = [(r & ~fixed) ^ ((population(r & bits) & 1) << N) for r in original]
                        assert len(row_space([r & column_mask for r in rows])) == 1 << size
                        target = accepted & cell
                        assert population(target) == 1 << (N - size - population(fixed))
                        pivots = []
                        while True:
                            short = next((r for r in rows if population(r & column_mask) < 3), None)
                            if short is None:
                                break
                            coefficients = short & column_mask
                            assert coefficients
                            pivot = coefficients & -coefficients
                            rows.remove(short)
                            rows = [r ^ short if r & pivot else r for r in rows]
                            pivots.append(short)
                            assert all(population(r & column_mask) <= 3 for r in rows)
                        assert support(rows + pivots) & cell == target
                        assert len(row_space([r & column_mask for r in rows])) == 1 << len(rows)
                        remaining = N - population(fixed) - len(pivots)
                        # Each fixed name saves a. Each lost independent row saves one.
                        assert (N-size) - (remaining-len(rows)) == population(fixed)
                        assert size-len(rows) >= affected
                        tested += 1
    assert (systems, tested) == (1401, 100872)
    print(f"Checked {systems} signed equation systems under {tested} restrictions")


def cost(nodes, output):
    """Price coefficients for a, 1, kappa*beta, beta on graphs without rows."""
    reads = census(nodes, output)
    marked = set()
    private = names_count = charge = 0
    for key, (op, x, y) in nodes.items():
        if op == "and" or (op == "xor" and all(
            base(v) in marked and reads[base(v)] == 1 for v in (x, y)
        )):
            marked.add(key)
            charge -= int(reads[key] >= 2)
        if op.startswith("p"):
            private += 1
        if op == "src":
            names_count += 1
        if op == "pxor" and reads[key] >= 2 and base(x) in marked and reads[base(x)] == 1:
            charge += 1
    ordinary = len(nodes)-private-names_count
    return names_count+private, ordinary, private, charge


def difference(start, end):
    assert len(start) == len(end)
    return tuple(x-y for x, y in zip(start, end))


# Collect distinct comparisons before checking the whole parameter interval.
bounds, steps, second_steps = set(), set(), set()


def verify_mean(block, passed, biased, *, early=None):
    """One question, or the two possible lengths of the step in A.8."""
    steps.add((block, passed, biased, early))


def verify_bound(saving, lower):
    bounds.add(difference(saving, lower))


def check_prices():
    # Clearing p^2(2+3p) gives degree <= 3 before weighting by answer probabilities.
    def margins(z):
        p, kappa, beta, a, d = parameters(z)
        scale = p*p*(2+3*p)

        def value(delta):
            forms, gates, premium, marks = delta
            return a*forms+gates+(kappa*premium+marks)*beta

        tests = {diff: scale*value(diff) for diff in bounds}
        for key in steps:
            block, passed, biased, early = key
            if early is None:
                prob = p if biased else Q(1, 2)
                diff = prob*value(block)+(1-prob)*value(passed)-d
            else:
                assert biased
                p8 = (1+Q(8, 5)*z)/2
                diff = value(early)+p8*value(block)+(1-p8)*value(passed)-3*d
            tests[key] = scale*diff
        p9 = (1+Q(5, 4)*z)/2
        for branches in second_steps:
            diff = 0
            for branch in branches:
                if len(branch) == 1:
                    diff += value(branch[0])-d
                else:
                    block, passed = branch
                    diff += p9*value(block)+(1-p9)*value(passed)-2*d
            tests[branches] = scale*diff
        return tests

    tight = bernstein(margins)
    print(f"Checked {len(bounds)} price differences and {len(steps)+len(second_steps)} expected savings "
          f"on 0 <= z <= 3/100, including {len(tight)} equalities")


def early_fold(plan):
    """Release y without changing the mark or readers of G."""
    assert plan.nodes["G"] == ("and", "0", "y")
    plan.nodes["G"] = "and", "0", "0"
    plan.verify()
    before = cost(plan.nodes, plan.output)
    plan.fold("y", "Y")
    return difference(before, cost(plan.nodes, plan.output))


def names(phases):
    nodes = setup(phases)
    nodes.update({"a": ("src", 16, None), "b": ("src", 32, None)})
    nodes["G"] = "and", "x", "y"
    return nodes


def fan(nodes, targets, wire, kind, mask):
    """Add a single or branching reader, returning an observable signal."""
    key = f"R{wire}"
    nodes[key] = ("pxor" if kind else "pand", wire, mask)
    targets.append(key)
    if kind == 2:
        nodes[key+"b"] = "and", key, "a"
        targets.append(key+"b")
    return key


def side(nodes, targets, mode):
    if mode == 0:
        return "z"
    nodes["W"] = "and", "a", "b"
    if mode == 2:
        targets.append("W")
    if mode in (3, 4):
        nodes["Z"] = "pxor", "W", 37
        if mode == 4:
            targets.append("Z")
        return "Z"
    if mode == 5:
        # A block leaves W with just a branching private XOR as its reader.
        fan(nodes, targets, "W", 2, 37)
    return "W"


def collapse_shared(nodes, output, z):
    """A.7, m=0. Replace G, X and P by h(y,z) and x AND (h XOR c)."""
    op, u, v = nodes["P"]
    assert base(u) == "G" and base(v) == "X"
    c = op == "and" and u == "-G" and v == "-X"
    smaller = dict(nodes)
    del smaller["G"]
    smaller["X"] = op, replace_wire(u, "G", "y"), replace_wire(v, "X", z)
    smaller["P"] = "and", "x", flip("X", c)
    # Output complementation on this internal wire is a free sign.
    if c:
        for key, (kind, a, b) in smaller.items():
            if kind != "src":
                a = replace_wire(a, "P", "-P")
                if not kind.startswith("p"):
                    b = replace_wire(b, "P", "-P")
                smaller[key] = kind, a, b
    out = replace_wire(output, "P", flip("P", c))
    before, after = evaluate(nodes), evaluate(smaller)
    assert before["P"] == read(after, flip("P", c))
    assert read(before, output) == read(after, out)
    saved = difference(cost(nodes, output), cost(smaller, out))
    assert saved[:3] == (0, 1, 0) and saved[3] >= -26


def shared_reader():
    # X and Y stand for J_x and J_y. If Y reads P or X, its deletion
    # replaces the fold and cannot also be counted as an extra deletion.
    checked = Counter()
    losses = Counter()
    cases = product(PHASES, range(5), range(5), (None, "X", "P"),
                    range(3), range(3), range(4))
    for signs4, mode, mask, link, second, kind, extra in cases:
        if (link and second == 2) or (link == "P" and kind):
            continue
        nodes = names(signs4)
        targets = ["Y"]
        z = side(nodes, targets, mode)
        nodes["X"] = "and", "x", z
        if mask == 4:
            nodes["P"] = "xor", "G", "X"
        else:
            nodes["P"] = "and", flip("G", mask & 1), flip("X", mask >> 1)
        if second == 2:
            nodes["W2"] = "and", "z", "-w"
            nodes["Y"] = "xor", "y", "W2"
            nodes["Y2"] = "and", "Y", "b"
            targets.append("Y2")
        else:
            nodes["Y"] = ("and" if second == 0 else "xor", "-y", link or "w")
        after = None if link == "P" else fan(nodes, targets, "P", kind, 26)
        attached = []
        if extra & 1:
            attached.append(fan(nodes, targets, "G", 1, 41))
        if extra & 2:
            attached.append(fan(nodes, targets, "X", 0, 23))
        output = attach(nodes, targets)
        initial = cost(nodes, output)
        saved = []
        for bit in BITS:
            p = Plan(nodes, output)
            p.set_source("x", bit)
            p.simplify("G")
            p.simplify("X")
            if bit == 0:
                p.simplify("P")
                if link:
                    p.simplify("Y")
                else:
                    p.fold("y", "Y")
                if after:
                    p.simplify(after)
                for gate in attached:
                    p.simplify(gate)
            saved.append(difference(initial, cost(p.nodes, p.output)))
        reads = census(nodes, output)
        m = sum(reads[key] >= 2 for key in ("G", "X"))
        if m == 0:
            collapse_shared(nodes, output, z)
        else:
            e = int(nodes[z][0] == "pxor" and reads[z] == 1)
            verify_bound(saved[0], (1, 4, m, -4-m+2*e))
            verify_bound(saved[1], (1, 2, 0, -m-e))
            verify_mean(*saved, biased=True)
            losses[m, e, -saved[1][3]] += 1
        checked[link] += 1
    assert checked == {None: 5400, "X": 3600, "P": 1200}
    assert losses[1, 1, 2] and losses[1, 0, 1]
    assert all(loss <= m+e for m, e, loss in losses)
    collapsed = sum(checked.values())-sum(losses.values())
    assert collapsed > 0
    print(f"A.7 common reader: {collapsed} two-gate rewrites, {sum(losses.values())} branching cases")


def ordinary_reader():
    # A.7, table for G,P. A passing P can convert its own discount
    # to a surcharge on W when the private XOR Z starts branching.
    checked = tight = 0
    for phases, op, extra in product(range(16), ("pass", "block", "xor"),
                                     (None, "pand", "pxor", "and")):
        nodes = names(phases)
        nodes["W"] = "and", "a", "b"
        nodes["Z"] = "pxor", "W", 37
        nodes["P"] = ("xor" if op == "xor" else "and"), flip("G", op == "pass"), "Z"
        nodes["P2"] = "and", "P", "w"
        nodes["U"] = "and", "z", "w"
        nodes["X"] = "xor", "x", "U"
        nodes["Y"] = "and", "y", "b"
        nodes["RY"] = "pand", "Y", 45
        targets = ["X", "U", "RY", "P", "P2"]
        if extra:
            nodes["R"] = extra, "G", ("w" if extra == "and" else 39)
            targets.append("R")
        output = attach(nodes, targets)
        initial = cost(nodes, output)
        saved = []
        for bit in BITS:
            q = Plan(nodes, output)
            q.set_source("x", bit)
            q.simplify("X")
            if bit == 0:
                fold = early_fold(q)
                assert fold == (0, 1, -1, 0)
            q.simplify("G")
            if bit == 0:
                q.simplify("P")
                if op == "block":
                    q.simplify("P2")
                if extra:
                    q.simplify("R")
            saved.append(difference(initial, cost(q.nodes, q.output)))
        if extra:  # (4-kappa) for G,P plus kappa for the fold
            verify_bound(saved[0], (1, 4, 0, -4))
        else:
            verify_bound(saved[0], (1, 4, -1, -1 if op == "xor" else -2))
        verify_bound(saved[1], (1, 2, 0, -int(bool(extra) or op == "xor")))
        if op == "pass" and not extra:
            assert saved == [(1, 4, -1, -2), (1, 2, 0, 0)]
            tight += 1
        verify_mean(*saved, biased=True)
        checked += 1
    assert (checked, tight) == (192, 16)
    print(f"Checked {checked} ordinary-reader examples, {tight} attaining loss (2+kappa)p")


def output_reader():
    """A.7: P can supply either phase of the output, with no paid reader."""
    hits = Counter()
    for ph, op, negate_z, sign in product(range(16), ("pass", "block", "xor"), BITS, BITS):
        nodes = names(ph)
        nodes["W"] = "and", "a", "b"
        nodes["Z"] = "pxor", "W", 37
        nodes["P"] = ("xor" if op == "xor" else "and"), flip("G", op == "pass"), flip("Z", negate_z)
        output = flip("P", sign)
        assert census(nodes, output)["P"] == 1
        q = Plan(nodes, output)
        q.set_source("x", 0)
        q.simplify("G")
        before = cost(q.nodes, q.output)
        q.simplify("P")
        expected = "0" if op == "block" else flip("Z", negate_z)
        assert q.output == flip(expected, sign)
        if op == "block":
            assert (q.answer & q.cell) in (0, q.cell)
            hits["constant"] += 1
        else:
            verify_bound(difference(before, cost(q.nodes, q.output)), (0, 1, 0, -2))
            hits["redirect"] += 1
    assert hits == {"constant": 64, "redirect": 128}
    print("A.7 P as signed output:", dict(hits))


def branching_graphs():
    """A.7 graphs with a product X and private readers of X."""
    cases = product(PHASES, range(4), ("and", "pass", "xor"), BITS,
                    (1, 2, 3), ("xor", "and"), ("P-X", "P-Y", "P-X-Y"))
    for phases, mode, op, neg, k, kind, edges in cases:
        direct = edges == "P-X-Y"
        if not direct and k == 1:
            continue
        nodes = names(phases)
        targets = []
        z = side(nodes, targets, mode)
        nodes["P"] = ("xor" if op == "xor" else "and"), flip("G", op == "pass"), z
        nodes["X"] = "and", flip("x", neg), ("P" if edges != "P-Y" else z)
        if edges == "P-X":
            nodes["W2"] = "and", "w", "a"
        nodes["Y"] = kind, "y", {"P-X": "W2", "P-Y": "P", "P-X-Y": "X"}[edges]
        nodes["Y2"] = "and", "Y", "b"
        targets.extend(("Y", "Y2"))
        readers = []
        for i in range(k):
            key = f"L{i}"
            readers.append(key)
            nodes[key] = ("pand" if i % 2 == 0 else "pxor"), "X", 11 + 2*i
            targets.append(key)
        yield nodes, attach(nodes, targets), neg, readers, edges


def branching_product():
    # A.7. The upstream P can lose its last read. A direct X -> Y edge
    # requires the opposite order, keeping X until P has been handled.
    checked = Counter()
    for nodes, output, neg, readers, edges in branching_graphs():
        k = len(readers)
        direct = edges == "P-X-Y"
        initial = cost(nodes, output)
        saved = []
        for bit in BITS:
            q = Plan(nodes, output)
            q.set_source("x", bit)

            def remove_x():
                q.simplify("X")
                if bit == neg:
                    for gate in readers:
                        q.simplify(gate)

            if not direct:
                before = cost(q.nodes, q.output)
                remove_x()
                if edges == "P-X":
                    # P had a single read. A pass leaves all k readers using P.
                    assert census(q.nodes, q.output)["P"] == (0 if bit == neg else k)
                    lower = (0, 1, 2, -1) if bit == neg else (0, 1, 0, -2)
                    verify_bound(difference(before, cost(q.nodes, q.output)), lower)
                if bit == 0:
                    early_fold(q)
            q.simplify("G")
            if bit == 0:
                if not census(q.nodes, q.output)["P"]:
                    assert edges == "P-X" and bit == neg
                    checked["unused P"] += 1
                    q.drop("P")
                else:
                    q.simplify("P")
                    if edges == "P-Y" and q.nodes["Y"][1] in ("0", "1"):
                        q.simplify("Y")
            if direct:
                remove_x()
                if bit == neg:
                    q.simplify("Y")
                elif bit == 0:
                    q.fold("y", "Y")
            saved.append(difference(initial, cost(q.nodes, q.output)))
        verify_mean(*saved, biased=not (direct and neg))
        checked[edges] += 1
    assert checked == {"unused P": 288, "P-X": 576, "P-Y": 576, "P-X-Y": 864}
    print("Checked 2016 branching products, including 288 with unused P")


def mixed():
    # Y has only one reader, the sum X. Bypassing X can temporarily
    # propagate a mark from Y into H. Fold Y before retiring G and P.
    checked = 0
    for phases, mask, sign, kind in product(range(16), range(3), BITS, BITS):
        nodes = names(phases)
        nodes["Y"] = "and", flip("y", sign), "a"
        nodes["X"] = "xor", "x", "Y"
        nodes["L"] = "and", "w", "z"
        nodes["H"] = "xor", "X", "L"
        nodes["H2"] = "and", "H", "a"
        nodes["P"] = ("xor" if mask == 2 else "and"), flip("G", mask == 1), "b"
        targets = ["H", "H2"]
        fan(nodes, targets, "P", kind, 37)
        output = attach(nodes, targets)
        initial = cost(nodes, output)
        saved = []
        for bit in BITS:
            q = Plan(nodes, output)
            q.set_source("x", bit)
            q.simplify("X")
            assert difference(initial, cost(q.nodes, q.output)) == (1, 1, 0, 1)
            if bit == 0:
                fold = early_fold(q)
                assert fold == (0, 1, -1, -1)
                assert difference(initial, cost(q.nodes, q.output)) == (1, 2, -1, 0)
            q.simplify("G")
            if bit == 0:
                q.simplify("P")
                if mask == 0:
                    q.simplify("RP")
            saved.append(difference(initial, cost(q.nodes, q.output)))
        verify_mean(*saved, biased=True)
        checked += 1
    assert checked == 192
    print(f"Checked {checked} mixed cases with a temporary mark")


def readers_of(q, gate):
    return [k for k, inst in q.nodes.items() if any(base(u) == gate for u in operands(inst))]


def private_changes(nodes, output, first, block, sums, hits):
    """Yield the changes at A, B and G and the total for each A.8 leaf."""
    second = "x" if first == "y" else "y"
    a, b = first.upper(), second.upper()
    assert list(nodes).index(a) > list(nodes).index(b)
    op, wire, _ = nodes[a]
    initial = cost(nodes, output)
    for answer in (None, 0, 1):
        q = Plan(nodes, output)
        bit = int(answer is not None)
        q.set_source(first, bit)
        before = cost(q.nodes, q.output)
        readers = readers_of(q, a)
        q.simplify(a)
        if op == "and" and bit == int(wire.startswith("-")):
            ordinary = [k for k in readers if not q.nodes[k][0].startswith("p")]
            for k in ordinary[:1] or readers:
                q.simplify(k)
        at_a = difference(before, cost(q.nodes, q.output))
        if answer is None:
            q.nodes["G"] = "and", "0", "0"
            q.verify()
            before = cost(q.nodes, q.output)
            q.fold(second, b)
        else:
            q.set_source(second, answer)
            before = cost(q.nodes, q.output)
            readers = readers_of(q, b)
            if not readers and base(q.output) != b:
                q.drop(b)
                hits["dead"] += 1
            else:
                blocked_b = q.nodes[b][:2] == ("and", "0")
                q.simplify(b)
                if readers and blocked_b:
                    q.simplify(readers[0])
        at_b = difference(before, cost(q.nodes, q.output))

        before = cost(q.nodes, q.output)
        for gate in ["G", "P"] + sums:
            q.simplify(gate)
        blocked = int((answer or 0) == block)
        gain = difference(before, cost(q.nodes, q.output))
        assert gain == (blocked, 1, 1+len(sums), -int(bool(sums))), gain
        yield answer, at_a, at_b, gain, difference(initial, cost(q.nodes, q.output))


def check_private_graph(nodes, output, first, block, sums, hits):
    """Use the later second read first, paying for G and its readers last."""
    local, saved = [], {}
    for answer, at_a, at_b, _, total in private_changes(nodes, output, first, block, sums, hits):
        local.append(at_a)
        verify_bound(at_b, (0, 1, -1, -1) if answer is None else (0, 1, 0, -2))
        saved[answer] = total
    assert local[1] == local[2]
    verify_bound(tuple(x+y for x, y in zip(local[0], local[1])), (0, 2, 0, 0))
    verify_mean(saved[block], saved[1-block], biased=True, early=saved[None])


def private_product():
    # A.8. The first question is fair. The second is biased toward
    # blocking P. Fixing G converts all its private readers at once.
    checked, hits = 0, Counter()
    cases = product(PHASES, ("and", "xor"), ("and", "xor"), range(3),
                    BITS, BITS, range(3))
    for phases, x_op, y_op, edge, sign, block, extras in cases:
        nodes = names(phases)
        nodes["P"] = "pand", flip("G", block), 37
        sums = []
        for j in range(extras):
            key = f"Q{j}"
            nodes[key] = "pxor", "G", 22 + j
            sums.append(key)
        if edge == 1:
            nodes["Y"] = y_op, "y", "w"
        nodes["X"] = x_op, flip("x", sign), ("Y" if edge == 1 else "z")
        if edge != 1:
            nodes["Y"] = y_op, "y", ("X" if edge == 2 else "w")
        output = attach(nodes, ["P", "X", "Y"] + sums)
        first = "x" if edge == 1 else "y"
        check_private_graph(nodes, output, first, block, sums, hits)
        checked += 1
    assert checked == 864
    print(f"Checked {checked} steps with a private product and up to two private sums")


def later_graphs():
    """A is X and B is Y. Always build X after Y and ask x first."""
    cases = product(PHASES, BITS, BITS, BITS, BITS, ("and", "xor"), ("and", "xor"),
                    ("z", "P", "Y"), ("w", "P", "W"), (0, 1, 2), (0, 1, 2))
    for ph, block, neg_x, neg_y, extra, op_x, op_y, parent_x, parent_y, fan_x, fan_y in cases:
        if parent_x != "Y" and fan_y == 0:
            continue
        nodes = names(ph)
        nodes["P"] = "pand", flip("G", block), 37
        if extra:
            nodes["S"] = "pxor", "G", 22
        nodes["W"] = "and", "a", "b"
        nodes["Y"] = op_y, flip("y", neg_y), parent_y
        nodes["X"] = op_x, flip("x", neg_x), parent_x
        targets = ["W"]
        if fan_y:
            nodes["RY"] = ("and", "Y", "a") if fan_y == 1 else ("pand", "Y", 9)
            targets.append("RY")
        if fan_x:
            nodes["RX"] = "pand", "X", 45
            targets.append("RX")
            if fan_x == 2:
                nodes["RX2"] = "pxor", "X", 41
                targets.append("RX2")
        else:
            nodes["RX"] = "and", "X", "P"
            targets.append("RX")
        targets.append("P")
        if extra:
            targets.append("S")
        tag = "direct" if parent_x == "Y" else "separate"
        yield nodes, attach(nodes, targets), block, ["S"] if extra else [], tag


def later_first():
    hits = Counter()
    for nodes, output, block, sums, tag in later_graphs():
        check_private_graph(nodes, output, "x", block, sums, hits)
        hits[tag] += 1
    assert hits == {"direct": 10368, "separate": 13824, "dead": 1728}
    print("A.8 later reader first:", dict(hits))


def critical_products():
    """Both choices of queried name in A.9(iii) give the same local comparison."""

    hits = Counter()
    for ph, nx, ny in product(range(16), BITS, BITS):
        nodes = names(ph)
        nodes["P"] = "pxor", "G", 37
        for u, t, w, neg, left, right, masks in [
            ("x", "X", "W", nx, "z", "w", (27, 21, 41)),
            ("y", "Y", "V", ny, "a", "b", (14, 54, 35)),
        ]:
            nodes[w] = "and", left, right
            nodes["U"+u] = "pxor", w, masks[0]
            nodes[t] = "and", flip(u, neg), w
            for i in range(2):
                nodes[t+str(i)] = "pxor", t, masks[1+i]
        targets = ["P", "Ux", "X0", "Y1", "a", "Uy", "z",
                   "P", "Y0", "w", "Ux", "b", "X1", "Uy"]
        output = attach(nodes, targets)
        initial = cost(nodes, output)
        values = evaluate(nodes)
        assert len({min(x, ALL ^ x) for x in values.values()}) == len(values)-1
        reads = census(nodes, output)
        assert all(reads[key] == 2 for key in ["W", "V", "Ux", "Uy", "P", "X", "Y"])
        for u, v, neg in [("x", "y", nx), ("y", "x", ny)]:
            for bit in BITS:
                q = Plan(nodes, output)
                q.set_source(u, bit)
                q.simplify("G")
                q.simplify("P")
                q.simplify(u.upper())
                if bit == neg:
                    q.simplify(u.upper()+"0")
                    q.simplify(u.upper()+"1")
                q.fold(v, v.upper())
                end = cost(q.nodes, q.output)
                change = tuple(x-y for x, y in zip(initial, end))
                assert change == ((1, 3, 2, -3) if bit == neg else (1, 3, 0, -1))
                hits[change] += 1
    assert sum(hits.values()) == 256
    verify_mean((1, 3, 2, -3), (1, 3, 0, -1), biased=True)
    print("A.9 two branching products, both choices:", dict(hits))


def private_after_sum():
    """A.9: one private sum P has only a private product Q as reader."""
    hits = Counter()
    for ph, mask, neg, offset in product(range(16), (1, 2, 3, 4, 5, 10, 15), BITS, BITS):
        nodes = names(ph)
        nodes["P"] = "pxor", "G", mask | (offset << N)
        nodes["Q"] = "pand", flip("P", neg), 42
        nodes.update(U=("and", "z", "a"), V=("and", "w", "b"),
                     Y=("xor", "y", "V"), X=("xor", "x", "U"))
        output = attach(nodes, ["Q", "X", "V", "Y", "U"])
        start = cost(nodes, output)
        branches = []
        for bit in BITS:
            q = Plan(nodes, output)
            q.set_source("x", bit)
            q.simplify("X")
            q.simplify("G")
            q.simplify("P")
            q.fold("y", "Y")
            assert q.nodes["P"][0] == "src" and census(q.nodes, q.output)["P"] == 1
            verify_bound(difference(start, cost(q.nodes, q.output)), (1, 3, 0, -1))
            signal = evaluate(q.nodes)["P"] & q.cell
            if signal in (0, q.cell):
                q.drop("P", str(int(bool(signal))))
                q.simplify("Q")
                branches.append((difference(start, cost(q.nodes, q.output)),))
            else:
                changes = []
                for answer in (neg, 1-neg):
                    child = Plan(q.nodes, q.output, q.cell)
                    child.set_source("P", answer)
                    child.simplify("Q")
                    assert not ((child.answer ^ q.answer) & child.cell)
                    changes.append(difference(start, cost(child.nodes, child.output)))
                branches.append(tuple(changes))
        second_steps.add(tuple(branches))
        hits[sum(len(branch) == 2 for branch in branches)] += 1
    assert hits == {1: 192, 2: 256}
    print("A.9 second question on one or both branches:", dict(hits))


def sum_into_product():
    # A branching private sum is the only reader of G. X feeds Y.
    checked = 0
    for phases, mode, neg, k, operation in product(
        PHASES, range(3), BITS, (1, 2, 3), ("xor", "and")
    ):
        nodes = names(phases)
        targets = []
        z = side(nodes, targets, mode)
        nodes["X"] = operation, "x", z
        nodes["Y"] = "and", flip("y", neg), "X"
        fan(nodes, targets, "G", 2, 27)
        readers = []
        for j in range(k):
            key = f"R{j}"
            nodes[key] = "pxor" if j % 2 else "pand", "Y", 49 - 2*j
            readers.append(key)
            targets.append(key)
        output = attach(nodes, targets)
        initial = cost(nodes, output)
        saved = []
        for bit in BITS:
            p = Plan(nodes, output)
            first = "x" if operation == "xor" and k == 1 else "y"
            p.set_source(first, bit)
            p.simplify("G")
            p.simplify("RG")
            if first == "x":
                p.simplify("X")
                p.fold("y", "Y")
            else:
                p.fold("x", "X")
                p.simplify("Y")
                if bit == neg:
                    for key in readers:
                        p.simplify(key)
            saved.append(difference(initial, cost(p.nodes, p.output)))
        verify_mean(*saved, biased=False)
        checked += 1
    assert checked == 216
    print(f"Checked {checked} graphs with a direct edge into a product")


def product_into_sum():
    """A.9(v): preserve all private reads until after the fold on a pass."""
    hits = Counter()
    for phases, mode, neg, k, v, branch in product(
        PHASES, range(6), BITS, (1, 2, 3), (1, 2), BITS
    ):
        nodes = names(phases)
        targets = ["Y"]
        z = side(nodes, targets, mode)
        nodes["X"] = "and", flip("x", neg), z
        nodes["Y"] = "xor", "y", "-X"
        if branch:
            nodes["Y2"] = "and", "Y", "b"
            targets.append("Y2")
        fan(nodes, targets, "G", 2, 27)
        if v == 2:
            nodes["S"] = "pxor", "G", 53
            targets.append("S")
        readers = [f"V{i}" for i in range(k)]
        for i, key in enumerate(readers):
            nodes[key] = ("pand" if i % 2 else "pxor"), "-X", 45-2*i
            targets.append(key)
        output = attach(nodes, targets)
        initial = cost(nodes, output)
        row = 0 if nodes[z][0] == "src" else min(census(nodes, output)[z], 2)
        block_cost, pass_cost = [(1, 1), (1, 2), (3, 1)][row]
        bonus = 1 if v == 1 else -1
        saved = []
        for block in (True, False):
            q = Plan(nodes, output)
            q.set_source("x", neg if block else 1-neg)
            q.simplify("G")
            q.simplify("RG")
            if v == 2:
                q.simplify("S")
            q.simplify("X")
            if block:
                q.simplify("Y")
                for key in readers:
                    q.simplify(key)
                lower = (1, 3, v+k, bonus-block_cost)
            else:
                assert census(q.nodes, q.output)[z] >= k+1
                before = cost(q.nodes, q.output)
                q.fold("y", "Y")
                assert difference(before, cost(q.nodes, q.output)) == (0, 1, -1, 0)
                lower = (1, 3, v-1, bonus-pass_cost)
            saved.append(difference(initial, cost(q.nodes, q.output)))
            verify_bound(saved[-1], lower)
        # Remove the claimed extra gains above d, then check against d itself.
        for biased, extra in [(False, (0, 0, 1, -2)), (True, (0, 0, 0, 1))]:
            verify_mean(*(difference(s, extra) for s in saved), biased=biased)
        hits[row] += 1
    assert hits == {0: 144, 1: 288, 2: 432}
    print("A.9 product into sum, both question laws:", dict(hits))


def sum_paths():
    # A.7 and A.9(ii). Check both the tempting fold after asking x and
    # the actual rewrite after asking x XOR y. Only the latter skips X.
    checked = Counter()
    for phases, length, marked, kind in product(
        range(16), range(31), BITS, ("and", "xor", "pxor")
    ):
        if length == 0 and not marked:
            continue  # no side inputs to vary
        nodes = names(phases)
        nodes["Z"] = "and", "a", "z"
        nodes["X"] = "xor", flip("x", phases & 1), "Z"
        prev = "X"
        for j in range(length):
            w = f"W{j}"
            v = f"V{j}" if marked else w
            nodes[v] = "pand", flip("b", j % 2), 3 + j
            if marked:
                nodes[w] = "and", "a", v
            key = f"T{j}"
            nodes[key] = "xor", prev, flip(w, (j+phases) % 2)
            prev = key
        nodes["Y"] = "xor", flip("y", (phases >> 1) & 1), prev
        nodes["U"] = "and", "Y", "w"
        private = kind == "pxor"
        nodes["P"] = kind, "G", (39 if private else "b")
        nodes["R"] = "and", "P", "a"
        output = attach(nodes, ["Y", "U", "P", "R"])
        initial = cost(nodes, output)
        original = evaluate(nodes)

        # A singly read marked AND at every side input propagates the
        # mark of Z to the fold. A private side gate stops it immediately.
        for bit in (BITS if private else (0,)):
            q = Plan(nodes, output)
            q.set_source("x", bit)
            if private:
                q.simplify("G")
                q.simplify("P")
            q.simplify("X")
            if private:
                before = cost(q.nodes, q.output)
                q.fold("y", "Y")
                fold = difference(before, cost(q.nodes, q.output))
            else:
                fold = early_fold(q)
            assert fold == (0, 1, -1, -marked), (length, kind, fold)

        ask = original["x"] ^ original["y"]
        saved = []
        for bit in BITS:
            cell = ask if bit else ALL ^ ask
            assert population(cell) == 32
            replacement = flip("Z", phases & 1)
            phase = bit ^ ((phases >> 1) & 1)
            # If x XOR y is one, G is zero and its ordinary reader is unary.
            p_wire = "P" if private or not bit else ("b" if kind == "xor" else "0")
            child = {}
            for key, node in nodes.items():
                if key in ("y", "G", "X") or (key == "x" and private):
                    continue
                if key.startswith("T"):
                    child[key] = "xor", replacement, node[2]
                    replacement = key
                elif key == "Y":
                    replacement = flip(replacement, phase)
                elif key == "P":
                    if private:
                        child[key] = "src", node[2] ^ (0 if bit else nodes["x"][1]), None
                    elif not bit:
                        child[key] = kind, "x", "b"
                elif node[0] in ("and", "xor"):
                    def redirect(wire):
                        return replace_wire(replace_wire(wire, "Y", replacement), "P", p_wire)
                    child[key] = node[0], redirect(node[1]), redirect(node[2])
                else:
                    child[key] = node
            actual = evaluate(child)
            for key in child:
                shift = original["x"] if key.startswith("T") else 0
                assert not ((actual[key] ^ original[key] ^ shift) & cell)
            for old, new in (("Y", replacement), ("P", p_wire), (output, output)):
                assert not ((read(actual, new) ^ read(original, old)) & cell)
            delta = difference(initial, cost(child, output))
            verify_bound(delta, (2, 0, 0, -29) if private else (1, 3+bit, 0, -29))
            saved.append(delta)
        verify_mean(*saved, biased=False)
        checked[kind, marked] += 1
    for kind in ("and", "xor", "pxor"):
        assert (checked[kind, 0], checked[kind, 1]) == (480, 496)
    print(f"Checked {sum(checked.values())} sum paths with zero to thirty internal gates")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    equations()
    shared_reader()
    ordinary_reader()
    output_reader()
    branching_product()
    mixed()
    private_product()
    later_first()
    critical_products()
    private_after_sum()
    sum_into_product()
    product_into_sum()
    sum_paths()
    check_prices()
