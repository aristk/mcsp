"""Finite checks for the exact affine decision tree in dense-mcsp.tex.

Python 3.9+, standard library only. Signed plans use names, ordinary AND
and XOR gates and gates with one private affine operand. Truth vectors
are packed in integers. No equality on a sample of the cell is used.
"""

from collections import Counter
from functools import lru_cache
from itertools import product


N = 6
ALL = (1 << (1 << N)) - 1
BITS = (0, 1)


@lru_cache(maxsize=None)
def form(mask):
    """The low N bits are coefficients and bit N is the offset."""
    return sum((bin(mask & (v | (1 << N))).count("1") % 2) << v for v in range(1 << N))


def signs(mask):
    """Express a two-input truth table as a constant, literal, signed AND or XOR."""
    at = [(mask >> j) & 1 for j in range(4)]
    if not (at[0] ^ at[1] ^ at[2] ^ at[3]):
        return ("0", "x", "y", "xor")[(at[0] ^ at[1]) + 2*(at[0] ^ at[2])], 0, 0, at[0]
    outside = int(sum(at) == 3)
    corner = at.index(1 - outside)
    return "and", 1 - (corner & 1), 1 - (corner >> 1), outside


def signed_gate(code, x, y, full):
    op, a, b, neg = code
    i = x ^ (a * full)
    j = y ^ (b * full)
    if op == "0":
        result = 0
    elif op == "x":
        result = i
    elif op == "y":
        result = j
    else:
        result = i & j if op == "and" else i ^ j
    return result ^ (neg * full)


def check_masks():
    full = 15
    codes = list(map(signs, range(16)))
    vectors = [0, full, 10, 12]
    direct = {
        (mask, x, y): sum(((mask >> (((x >> i) & 1) + 2*((y >> i) & 1))) & 1) << i
                          for i in range(4))
        for mask, x, y in product(range(16), range(16), range(16))
    }
    count = 0
    for m, i, j in product(range(16), range(4), range(4)):
        first = direct[m, vectors[i], vectors[j]]
        signed = signed_gate(codes[m], vectors[i], vectors[j], full)
        assert signed == first
        raw_inputs = vectors + [first]
        normalized = vectors + [signed]
        for k, a, b in product(range(16), range(5), range(5)):
            answer = direct[k, raw_inputs[a], raw_inputs[b]]
            assert answer == signed_gate(codes[k], normalized[a], normalized[b], full)
            count += 1
    assert count == 102400
    print(f"Checked {count} two-gate descriptions against signed gates")


def exchange():
    # The five inputs have a single parity relation, tested at both offsets.
    # After the chosen gate, use every old name and also the chosen output.
    count = 0
    for parity in BITS:
        cell = form(31) if parity else ALL ^ form(31)
        sources = [form(1 << i) for i in range(5)]
        for k in (1, 2):
            seen = set()
            for roots in product(range(1, 31), repeat=k):
                if k == 2 and (roots[0] ^ roots[1]) in (0, 31):
                    continue
                if k == 2 and not (roots[0] & ~roots[1]):
                    roots = roots[::-1]
                # Both input orders can give the same oriented pair.
                if roots in seen:
                    continue
                seen.add(roots)
                first = roots[0] & ~(roots[1] if k == 2 else 0)
                dropped = [(first & -first).bit_length() - 1]
                if k == 2:
                    dropped.append((roots[1] & -roots[1]).bit_length() - 1)
                for phases in product(BITS, repeat=k):
                    named = [form(mask | (bit << N)) for mask, bit in zip(roots, phases)]
                    true_roots = []
                    for mask, bit in zip(roots, phases):
                        acc = bit * ALL
                        for i, raw in enumerate(sources):
                            if mask & (1 << i):
                                acc ^= raw
                        true_roots.append(acc)
                    assert true_roots == named
                    assert all((v & cell) not in (0, cell) for v in named)
                    ready = {i: w for i, w in enumerate(sources) if i not in dropped}
                    gates = 0
                    for j in reversed(range(k)):
                        mask = roots[j] ^ (1 << dropped[j])
                        acc = named[j] ^ (ALL * phases[j])
                        for i in range(5):
                            if (mask >> i) & 1:
                                acc ^= ready[i]
                                gates += 1
                        ready[dropped[j]] = acc
                    assert gates == sum(bin(mask).count("1") - 1 for mask in roots)
                    assert [ready[i] for i in range(5)] == sources
                    before = true_roots[0] & (true_roots[1] if k == 2 else form(21))
                    after = named[0] & (named[1] if k == 2 else form(21))
                    for i in range(5):
                        before = (before ^ sources[i]) if i % 2 else (before & sources[i])
                        after = (after ^ ready[i]) if i % 2 else (after & ready[i])
                        assert not ((before ^ after) & cell)
                    count += 1
    assert count == 5640
    print(f"Checked {count} source exchanges on five names subject to one parity relation")


def flip(wire, sign=1):
    if not sign:
        return wire
    if wire in ("0", "1"):
        return "0" if wire == "1" else "1"
    return wire[1:] if wire.startswith("-") else "-" + wire


def base(wire):
    return wire.lstrip("-")


def read(values, wire):
    return values[base(wire)] ^ (ALL if wire.startswith("-") else 0)


def replace_wire(wire, old, target):
    return flip(target, wire.startswith("-")) if base(wire) == old else wire


def affine(nodes, wire):
    if wire in ("0", "1"):
        return int(wire) << N
    op, mask, _ = nodes[base(wire)]
    assert op == "src"
    return mask ^ (int(wire.startswith("-")) << N)


def operands(node):
    op, a, b = node
    if op == "src":
        return ()
    return (a,) if op.startswith("p") else (a, b)


def evaluate(nodes):
    values = {"0": 0, "1": ALL}
    for key, (op, a, b) in nodes.items():
        if op == "src":
            values[key] = form(a)
        else:
            assert op in ("and", "xor", "pand", "pxor")
            x = read(values, a)
            y = form(b) if op.startswith("p") else read(values, b)
            values[key] = (x ^ y) if op.endswith("xor") else (x & y)
    return values


def census(nodes, output):
    reads = Counter(base(x) for node in nodes.values() for x in operands(node))
    reads[base(output)] += 1
    return reads


def price(nodes):
    return sum(1 if op in ("and", "xor") else 6 for op, _, _ in nodes.values())


class Plan:
    def __init__(self, nodes, output, cell=ALL):
        self.nodes = dict(nodes)
        self.output = output
        self.cell = cell
        self.start = price(nodes)
        self.reference = evaluate(nodes)
        self.answer = read(self.reference, output)
        self.edits = 0

    def verify(self):
        val = evaluate(self.nodes)
        for key in self.nodes:
            assert not ((val[key] ^ self.reference[key]) & self.cell), key
        assert not ((read(val, self.output) ^ self.answer) & self.cell)
        self.edits += 1

    def saving(self):
        return self.start - price(self.nodes)

    def cut(self, question, bit):
        child = self.cell & (question if bit else ALL ^ question)
        assert 2 * bin(child).count("1") == bin(self.cell).count("1")
        self.cell = child

    def drop(self, key, target=None):
        """Forward a literal to all readers or remove an unused instruction."""
        if target is None:
            assert census(self.nodes, self.output)[key] == 0
        else:
            values = evaluate(self.nodes)
            assert not ((read(values, target) ^ values[key]) & self.cell)
            for name, node in self.nodes.items():
                op, x, y = node
                if op != "src":
                    x = replace_wire(x, key, target)
                    if not op.startswith("p"):
                        y = replace_wire(y, key, target)
                    self.nodes[name] = op, x, y
            self.output = replace_wire(self.output, key, target)
        del self.nodes[key]
        self.verify()

    def fold(self, name, key):
        assert census(self.nodes, self.output)[name] == 1
        op, x, y = self.nodes[key]
        assert op in ("and", "xor")
        if base(y) == name:
            x, y = y, x
        assert base(x) == name
        self.nodes[key] = "p" + op, y, affine(self.nodes, x)
        self.drop(name)

    def simplify(self, key):
        """Delete a unary gate, or store its private literal as an affine source."""
        op, x, y = self.nodes[key]
        if op.startswith("p"):
            if op == "pxor":
                self.nodes[key] = "src", y ^ affine(self.nodes, x), None
                self.verify()
            elif x == "0":
                self.drop(key, "0")
            else:
                assert x == "1"
                self.nodes[key] = "src", y, None
                self.verify()
            return
        assert op in ("and", "xor")
        if y in ("0", "1"):
            x, y = y, x
        if x in ("0", "1"):
            target = flip(y, int(x)) if op == "xor" else ("0" if x == "0" else y)
        else:
            assert base(x) == base(y)
            target = str(int(x != y)) if op == "xor" else (x if x == y else "0")
        self.drop(key, target)

    def set_source(self, key, bit):
        self.cut(self.reference[key], bit)
        self.drop(key, str(bit))


def setup(phases=0):
    return {
        label: ("src", (1 << i) ^ (((phases >> i) & 1) << N), None)
        for i, label in enumerate("xyzw")
    }


def attach(nodes, targets):
    """Make every local output observable by later instructions."""
    output = targets[0]
    for i, other in enumerate(targets[1:]):
        key = f"out{i}"
        nodes[key] = ("xor" if i % 2 == 0 else "and", output, other)
        output = key
    return output


def normalization():
    """Pointwise examples of normalization on proper affine cells."""
    total = 0
    for phases, s, t in product(range(16), BITS, BITS):
        nodes = setup(phases)
        # Identical products up to argument order, a repeated argument,
        # an affine sum, a private sum and an unused instruction.
        nodes["A"] = "and", flip("x", s), "-w"
        nodes["B"] = "and", "-w", flip("x", s)
        nodes["C"] = "xor", "y", "z"
        nodes["D"] = "and", "-B", flip("A", t)
        nodes["E"] = "pxor", "-x", 41
        nodes["unused"] = "xor", "B", "D"
        output = attach(nodes, ["A", "-B", "C", "D", "E"])
        p = Plan(nodes, output)

        def potential():
            return price(p.nodes), sum(op.startswith("p") for op, _, _ in p.nodes.values())

        p.cut(p.reference["C"] ^ p.reference["x"], t)
        before = potential()
        p.drop("unused")
        assert potential() < before
        before = potential()
        p.drop("B", "A")
        assert potential() < before
        before = potential()
        p.simplify("D")
        assert potential() < before
        before = potential()
        p.drop("C", flip("x", t))
        assert potential() < before
        before = potential()
        p.simplify("E")
        assert potential() < before
        total += 1
    # This case depends only on phases, op and v. The private operand can
    # become fixed on a cell while the stored argument still varies.
    for phases in range(16):
        for op, v in product(("pand", "pxor"), BITS):
            ns = setup(phases)
            ns["P"] = op, "-z", 51
            ns["R"] = "xor", "P", "w"
            q = Plan(ns, "R")
            q.cut(form(51), v)
            target = flip("-z", v) if op == "pxor" else ("-z" if v else "0")
            q.drop("P", target)
            total += 1
    assert total == 128
    print(f"Checked {total} normalization examples")


def check_fold_example():
    """Replay the two substitutions in the worked example of Section 3.3."""
    nodes = {
        "x": ("src", 1, None), "y": ("src", 2, None), "z": ("src", 4, None),
        "Pi": ("and", "x", "y"), "A": ("xor", "x", "z"),
        "B": ("and", "y", "z"), "P": ("xor", "Pi", "z"),
        "sum": ("xor", "A", "B"), "T": ("and", "sum", "P"),
    }
    assert price(nodes) == 24
    for bit, expected in enumerate((14, 16)):
        plan = Plan(nodes, "T")
        plan.set_source("x", bit)
        plan.simplify("Pi")
        plan.simplify("A")
        if bit == 0:
            plan.simplify("P")
            plan.fold("y", "B")
            assert plan.nodes["B"] == ("pand", "z", 2)
        else:
            assert census(plan.nodes, plan.output)["y"] == 2
        plan.verify()
        assert price(plan.nodes) == expected
    print("Worked example verified on both branches: prices 24 -> 14, 16")


def steps():
    counts = Counter()
    ordinary = ("xor", "and")
    edits = 0

    def finish(p, expected):
        nonlocal edits
        p.verify()
        assert p.saving() >= expected, (p.saving(), expected)
        edits += p.edits

    for signs4 in range(16):
        # A source x read privately and also read elsewhere.
        for neg in BITS:
            nodes = setup(signs4)
            nodes["P"] = "pand", flip("x", neg), 21
            nodes["Q"] = "xor", "x", "z"
            output = attach(nodes, ["P", "Q"])
            for bit in BITS:
                p = Plan(nodes, output)
                p.set_source("x", bit)
                p.simplify("P")
                finish(p, 12 if bit == neg else 6)
            counts["private"] += 1

        # A shared sum, with or without a product using the same two sources.
        for also_product, reader, neg in product(BITS, ("and", "xor", "pand"), BITS):
            nodes = setup(signs4)
            if also_product:
                nodes["G"] = "and", "x", "y"
            nodes["J"] = "xor", "x", "y"
            nodes["P"] = reader, flip("J", neg), (19 if reader == "pand" else "w")
            if not also_product:
                nodes["Q"] = "and", "J", "-z"
            output = attach(nodes, ["P", "G" if also_product else "Q"])
            for bit in BITS:
                p = Plan(nodes, output)
                p.cut(p.reference["J"], bit)
                p.drop("x", flip("y", bit))
                p.drop("J", str(bit))
                if also_product:
                    p.simplify("G")
                else:
                    p.simplify("Q")
                p.simplify("P")
                finish(p, (12 if bit == neg else 6) if reader == "pand" else 9)
            counts["common XOR" if also_product else "shared sum"] += 1

        for a, b in product(ordinary, repeat=2):
            nodes = setup(signs4)
            nodes["G"] = "and", "x", "y"
            nodes["A"] = a, "-x", "z"
            nodes["B"] = b, "x", "-w"
            output = attach(nodes, ["A", "B", "G"])
            for bit in BITS:
                p = Plan(nodes, output)
                p.set_source("x", bit)
                for gate in ("G", "A", "B"):
                    p.simplify(gate)
                finish(p, 9)
            counts["three reads"] += 1

        # G singles out 11. J singles out another corner in the same line.
        for dx, dy in ((0, 1), (1, 0), (1, 1)):
            nodes = setup(signs4)
            nodes["G"] = "and", "x", "y"
            nodes["J"] = "and", flip("x", dx), flip("y", dy)
            output = attach(nodes, ["G", "J"])
            for on_line in BITS:
                p = Plan(nodes, output)
                q = (p.reference["x"] if dy else 0) ^ (p.reference["y"] if dx else 0)
                p.cut(q, (dx ^ dy) ^ (1-on_line))
                if on_line:
                    saved = "x" if dx else "y"
                    p.drop("G", saved)
                    p.drop("J", flip(saved))
                    p.drop("y" if dx else "x")
                else:
                    p.drop("G", "0")
                    p.drop("J", "0")
                    p.drop("x")
                    p.drop("y")
                finish(p, 6 if on_line else 12)
            counts["common AND"] += 1

        # The second reader of x uses G. The other reader may use it too.
        for a, b, parent, neg in product(ordinary, ordinary, ("G", "z", "X"), BITS):
            nodes = setup(signs4)
            nodes["G"] = "and", "x", "y"
            nodes["X"] = a, flip("x", neg), "-G"
            nodes["Y"] = b, "-y", parent
            output = attach(nodes, ["G", "X", "Y"])
            for bit in BITS:
                p = Plan(nodes, output)
                p.set_source("y", bit)
                for gate in ("G", "X", "Y"):
                    p.simplify(gate)
                finish(p, 9)
            counts["direct edge"] += 1

        # Distinct second reads, in both dependency orders and independently.
        for a, b, edge, kind in product(ordinary, ordinary, range(3), range(6)):
            nodes = setup(signs4)
            nodes["G"] = "and", "x", "y"
            if edge == 1:
                nodes["Y"] = b, "-y", "w"
                nodes["X"] = a, "x", "-Y"
            else:
                nodes["X"] = a, "x", "-z"
                nodes["Y"] = b, "-y", "X" if edge == 2 else "w"
            if kind < 2:
                nodes["P"] = ordinary[kind], "-G", "X"
            elif kind < 4:
                nodes["P"] = "pxor", "-G", 22
                if kind == 3:
                    nodes["Q"] = "pxor", "G", 7
            else:
                nodes["P"] = "pand", flip("G", kind-4), 35
                nodes["Q"] = "pxor", "G", 7
            output = attach(nodes, ["X", "Y", "P"] + (["Q"] if "Q" in nodes else []))
            for bit in BITS:
                for second in (BITS if bit and kind >= 4 else (None,)):
                    p = Plan(nodes, output)
                    p.set_source("x", bit)
                    p.simplify("G")
                    p.simplify("X")
                    assert p.saving() == 8
                    if bit and kind >= 4:
                        p.set_source("y", second)
                        p.simplify("Y")
                        p.simplify("P")
                        finish(p, 21 if second == kind-4 else 15)
                    elif kind in (2, 3):
                        p.simplify("P")
                        if kind == 3:
                            p.simplify("Q")
                        p.fold("y", "Y")
                        finish(p, 9)
                    elif not bit:
                        p.fold("y", "Y")
                        if kind < 2:
                            p.simplify("P")
                        finish(p, 10 if kind < 2 else 9)
                    else:
                        finish(p, 8)
            counts[("ordinary", "private sums", "second question")[kind // 2]] += 1

    assert (sum(counts.values()), edits) == (1872, 23152)
    print(f"Checked {sum(counts.values())} step examples and {edits} edit or end checks")
    print(dict(counts))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    check_masks()
    exchange()
    normalization()
    check_fold_example()
    steps()
