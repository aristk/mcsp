# A Superlinear Circuit Lower Bound for the Minimum Circuit Size Problem

[Arist Kojevnikov](https://orcid.org/0009-0008-3261-939X) · Version 0.1.0, 1 January 2027 · [DOI 10.5281/zenodo.25897158](https://doi.org/10.5281/zenodo.25897158)

[Paper (PDF)](superlinear-mcsp.pdf) · [LaTeX source](superlinear-mcsp.tex) · [Lean proofs](lean/README.md) · [Quantitative estimates](constants.md) · [Finite checks](checks/) · [Checksums](SHA256SUMS) · [Citation](CITATION.cff)

## The circuit under study

The input $X$ is the complete truth table of one Boolean function, $N=2^n$ bits. An inner circuit reads an $n$-bit address and returns the addressed bit. Write $C(X)$ for its minimum gate count. The outer circuit sees the whole table and has a single output. For example, it computes

$$
X\longmapsto \left[C(X)\le \left\lfloor\frac{N}{2n}\right\rfloor\right].
$$

Both circuits may use any of the sixteen binary operations, arbitrary depth and unrestricted fan-out. In ordinary MCSP, the threshold $s$ is also part of the input in binary, giving input length $N+O(n)$. Fixing those input bits to $\lfloor N/(2n)\rfloor$ cannot increase the gate count.

[Theorem 1](superlinear-mcsp.pdf#page=1) treats every fixed $0<c<1$ and allows $c$ to depend on $n$. With $m=\min(c,1-c)$ and $\lambda=2^{-272}$, every deterministic outer circuit accepting all $X$ with $C(X)\le \lfloor cN/n\rfloor$ and rejecting all $X$ with $C(X)>\lfloor(c+\lambda m)N/n\rfloor$ has size $\Omega(mN n^\sigma)$ for an absolute $\sigma>0$, uniformly when $mn\ge B_*\log n$ for a sufficiently large absolute $B_*$. In particular the bound is $\Omega_c(N(\log N)^\sigma)$ for every fixed $0<c<1$. The proof gives no numerical value for $\sigma$. The endpoint $c=1$, unrestricted randomized solvers and arbitrary existential witnesses remain open.

[Corollary 4](superlinear-mcsp.pdf#page=5) restricts both sides at once. Fix the zero suffix on all inputs. Among the remaining tables, require acceptance only for permuted lists with arbitrary filler that admit an inner circuit of size at most $\lfloor cN/n\rfloor$ and depth at most $\lfloor\log(cN/\log n)\rfloor+11$. The rejection threshold still measures unrestricted circuit size. At $c=1/2$ the outer circuit can omit the last $3\lambda N$ input pins entirely. The [construction](superlinear-mcsp.pdf#page=27) groups $\Theta(\log n)$ rows so each column within a group is represented by a signed input bit. Even without a size bound, covering every table in this YES family requires depth at least $\lfloor\log(cN/\log n)\rfloor$. The proof absorbs a logarithmic loss by decreasing the absolute exponent.

[Corollary 5](superlinear-mcsp.pdf#page=5) applies with either set of promises. A verifier of size $G$ whose count of accepting witnesses is nonzero modulo $2^r$ on positive tables and zero modulo $2^r$ on negative tables satisfies $2^r(G+1)=\Omega(mN n^\sigma)$. If positive tables have between one and $d$ accepting witnesses and negative tables have none, then $d(G+1)=\Omega(mN n^\sigma)$ even for growing $d$. Both bounds allow the [Hamming relaxation](superlinear-mcsp.pdf#page=6) on the negative side.

[Theorem 17](superlinear-mcsp.pdf#page=29) concerns one verifier with $G$ gates and an arbitrary finite number of witness bits. If its positive and negative accepting counts form disjoint sets with $d$ values in all, then $d(G+1)=\Omega(mN n^{\sigma_1})$. For disjoint residues modulo $p^r$ at a fixed prime $p$ the analogous bound charges $p^r$ in place of $d$, covering unbounded powers of two on positive inputs when negative inputs have no witnesses. For a circuit using independent fair random bits the first bound applies when its acceptance probabilities on the required classes are disjoint, charging the number of distinct probabilities.

[Corollary 18](superlinear-mcsp.pdf#page=33) applies the same lower bound to matrix entry and row access, systems of positive conjunctions, bipartite graph functions, binary linear maps and bilinear forms. It uses one family of matrices with distinct rows of weight $d/2$, incomparable column supports and a matching covering all $d$ columns.

## Reading the argument

| Pages | What to check |
| --- | --- |
| [1–5](superlinear-mcsp.pdf#page=1) | One copy of a list and a permutation suffice to compute the positive tables. Counting bounds the number of accepted pairs. Page 5 treats the Shannon threshold, inner depth and witness counts. |
| [6–10](superlinear-mcsp.pdf#page=6) | Allow a small Hamming tolerance. Compare splices, find four fixed lists and recover whole words with a common permutation. |
| [11–12](superlinear-mcsp.pdf#page=11) | Cancel bad records, match selected table entries to requests and combine sixteen instances into one recursive call. |
| [13–18](superlinear-mcsp.pdf#page=13) | A network checks a computation. The program evaluates the network at an input describing that network. Lemma 10 gives the required compression. |
| [18–25](superlinear-mcsp.pdf#page=18) | Prove Lemma 10. Figure 2 illustrates the two placements. Section 13 fixes the first routing length before choosing later lengths. |
| [25–29](superlinear-mcsp.pdf#page=25) | Appendix A gives the three auxiliary constructions and the shallow circuits for Corollary 4. |
| [29–32](superlinear-mcsp.pdf#page=29) | Appendix B proves Theorem 17 using a common binomial basis, signed cancellation, a common prime and word comparisons. |
| [33–34](superlinear-mcsp.pdf#page=33) | Appendix C proves Corollary 18 by balancing the words, placing their bits and sharing gates across repeated rows. |
| [35](superlinear-mcsp.pdf#page=35) | Appendix D gives the verification scope and AI disclosure, followed by the references. |

## Notation across sections

| Symbol | Earlier use | Later use |
| --- | --- | --- |
| $D$ | Density allowance $2^{\varepsilon T}$ in §§3–4 | Input to the program in §§8–9, with $D_0=L_0b$ reserved for the graph size in §§12–13 |
| $J$ | A splice in §4 and the set of marked errors in §6 | Group length in §9 and a linear map in Appendix A. Section 10 uses a universe of size $r^2=2^{24}$. |
| $b$ | Upper threshold in §1, output bit in §5 and block length in §7 | Field width $b_H$ on p. 17, second wire width in §10, color bit in §11.2 and a power of two in §12 |
| $P,Q$ | Positions and copies in §§8–9 | Terms of the two-wire identity in §10. The count $P$ resumes in §11. |
| $H_0,H$ | The first routing length fixes the graph, $d_0,r,b_0,C$ and then $\alpha$. | The later length $H$ determines $s,W,Y,Z,Q,J,U$ once these constants are fixed. |

[Proposition 9](superlinear-mcsp.pdf#page=12) gives the cost at a single length. The two-length argument starts on [page 13](superlinear-mcsp.pdf#page=13). If no first test meets (18), the lower bound follows with exponent $\chi$. Otherwise fix one such test at $H_0$. It determines a positive $\eta$ for which the argument rules out tests of cost at most $LH^{1+\eta/2}$ at every sufficiently large $H$. The [storage summary](superlinear-mcsp.pdf#page=16) separates the two evaluation passes. The [request diagram](superlinear-mcsp.pdf#page=17) orders bits from least to most significant, with schematic field widths.

## Lean proof and quantitative note

* The [quantitative note](constants.md) separates the direct transfer at a single length from the choice of a first short routing test. It gives explicit contraction parameters and describes why the current argument still lacks a numerical unconditional exponent.
* [Main.theorem1, Main.exact_half and Main.lemma2](lean/SuperlinearMcsp/Main.lean) prove the uniform gap bound, the exact middle threshold and the sparse relation bound for parity tests. They have no compiler or evaluation hypotheses.
* The [depth and witness results](lean/README.md#depth-witnesses-and-hamming-error) cover Corollaries 4 and 5, both depth bounds in Appendix A.4 and the Hamming relaxation. The [Lean guide](lean/README.md) gives the build and audit commands. Theorem 17 is partially formalized. Corollary 18 has a paper proof and finite checks.

## Build the paper

The paper is a single TeX file with TikZ figures and an embedded bibliography. For the bundled 35-page PDF, use Tectonic 0.17.0 in a clean directory containing only `superlinear-mcsp.tex`. The command below fixes the PDF timestamp to the manuscript date. Tectonic reruns TeX as needed. The TeX bundle affects line and page breaks.

```sh
SOURCE_DATE_EPOCH=1798761600 tectonic superlinear-mcsp.tex
```

For a pdfLaTeX build use a TeX installation with TikZ, Latin Modern and `enumitem`. The packages `microtype` and `needspace` are optional. Three passes suffice from a clean directory.

```sh
set -e
for pass in 1 2 3; do
    pdflatex -no-shell-escape -halt-on-error superlinear-mcsp.tex
done
```

## Verify the companion files

The two papers have separate version numbers and citation files. The tag for this version is `superlinear-v0.1.0`. The tag `v0.1.0` belongs to the [dense paper](../dense/README.md).

The SHA-256 digest of [SHA256SUMS](SHA256SUMS) for this version is `88762df822f13b0dbe404d10598bb1ff1b01712a1e0b5c486d13f30e0cecd4e2`. The manifest covers every Lean source, the audit and short proofs, the toolchain, Lake configuration and dependency pins, and the five Python scripts. The [dense project's manifest](../dense/SHA256SUMS) covers the local Lean dependency. Its SHA-256 digest is `8a7c89816c5250128a03d8edc99077f71aa8d672e35714a4ff7fe38e6252a73e`. Run from `superlinear/` with Python 3.10 or later, the standard library and assertions enabled. Both Python 3.10.21 and 3.14.4 were tested.

```sh
shasum -a 256 SHA256SUMS
shasum -a 256 -c SHA256SUMS
(cd ../dense && shasum -a 256 SHA256SUMS && shasum -a 256 -c SHA256SUMS)
python3 -B checks/check_examples.py
python3 -B checks/check_direct.py
python3 -B checks/check_layout.py
python3 -B checks/check_matching.py
python3 -B checks/check_matrix_transfer.py
```

For the formal verification, follow the [Lean build and audit instructions](lean/README.md#reproduce-the-checks). Keep `dense/lean` and `superlinear/lean` in the same checkout.

## Scope of the finite checks

| Source | Domain and result |
| --- | --- |
| [Table examples](checks/check_examples.py) | 180 choices of length and density near binary rounding boundaries, including the leading counting term with the Hamming allowance. The asymptotic remainder is excluded. All 348,502 reciprocal divisions for $1\le n\le9$ and $1\le w<2^n$, plus 46,648 small examples of the alternative word-by-word layout. |
| [Partial tables and counting](checks/check_examples.py) | 62,230 addresses across 7,903 choices of split, group size, prefix length and data, including the empty table. The bounds for the filler and the number of inputs read are checked at 36 normalized parameter choices. |
| [Column layout](checks/check_examples.py) | All 547,386 addresses in 9,747 layouts for $1\le n\le6$, $k\in\{1,2,4\}$, every fitting positive width, filler length and permutation. This includes 5,660 partial filler columns. The check compares source pins symbolically. |
| [Row classes and multiplexers](checks/check_examples.py) | 16,480 checks of signed literals and 443,904 reads on 320 layouts, including different signs for the two copies and a partial filler column. The alternating multiplexer is tested on 10,922 symbolic addresses across all 127 partitions into consecutive blocks of up to seven address bits in total. The depth recurrence is checked at 8,346 positive address lengths. The 180 parameter choices also test the data and formula counts for the lower bound. |
| [Four-way column split](checks/check_examples.py) | 1,281,840 addresses across 12,390 layouts with $p\in\{1,2,4\}$, widths $4,8$ and group sizes $1,3,4,5,7$. The two intervals, low-bit lookup and inverse row selection are checked against the original source pins. The 180 parameter choices test the rounding and depth estimates for both constructions. |
| [Sparse reads and counts](checks/check_examples.py) | 256 two-request inputs, 24,576 candidate traces including repeats and blanks, and 2,040 counts for moduli $2^r$ with $1\le r\le 8$. |
| [Splices and linearity](checks/check_direct.py) | 90 sampled relations on three-bit strings, seed 31. The reconstruction maps cover 4,695 records. Integer products also check an independent estimate using conditional entropy. Section 4.1 counts descriptions directly. All 512 triples of three-bit masks and 512 Boolean functions or perturbations in the linearity check. |
| [Four lists and matching](checks/check_matching.py) | 16,777,216 assignments with 2,048 perfect completions. All 46,656 inputs to a small table test, 373,248 subset choices including 82,944 cases with repeated requests. The scan of inverse maps checks 50,363 pairs of blank patterns and permutations on up to six slots. |
| [Binomial basis](checks/check_matching.py) | 2,462 nonempty partial Boolean targets over primes 2, 3, 5 and 7. The nested formula is compared with independent interpolation. Repeating samples to force $d>p$ gives 22,164 checks beyond the first period. Also 700 residue tables. |
| [Matrix restriction](checks/check_matrix_transfer.py) | All 87,380 words of even length 2 through 16. Forty toy layouts, 28 permutation cases, symbolic disjointness and synthesis for group widths 1, 3 and 5, seed 20270101. Twelve exact large-parameter checks. |
| [Labels and sorting](checks/check_direct.py) | For the alternative five-list construction at $k=2$ and one fixed choice of lists, all 262,144 assignments of maps, one-bit data and supplied labels. All $8!$ orders with two blocks, plus 40 samples each with four and eight blocks, seed 11. The inverse transfer map orders the blanks. |
| [Two wires and packing](checks/check_direct.py) | 15,057 small deletion and insertion cases. The actual encoding has 55,053 bits per block. All counts of the two letter types up to 500 blocks. 10,795 XOR intervals with widths sampled using seed 42. 360 color-pair tables using seed 122. |
| [Full placements](checks/check_layout.py) | One degree-four graph with parallel edges and two loops. All 128 common color shifts. For each placement there are 8,192 lifted slots and 2,048 ends per group. Also 53,042 exchanges of bit indices for $1\le H_0\le9$. |
| [Leaf requests](checks/check_layout.py) | 1,032 caches and 3,431 pairs of requests, including 17 word crossings. The check compares all recovered fields with the original streams in XOR order. It exhausts the two-port width patterns in $\{0,64\}^8$ for four positions and samples larger inputs with seed 157. |

These checks exercise finite examples and numerical margins. They do not prove the existence of the auxiliary lists, the contraction estimate or the asymptotic simulation bounds, and no proof in the paper uses their outputs.

## Use of AI and licenses

The author used OpenAI Codex to help develop and check proofs, edit the manuscript, write and run the Python checks and develop the partial Lean 4 formalization. Google Gemini assisted with independent proof review, exposition edits and manuscript checks. The author reviewed all arguments and takes responsibility for the paper.

The paper ([superlinear-mcsp.pdf](superlinear-mcsp.pdf), [superlinear-mcsp.tex](superlinear-mcsp.tex) and the author's figures) is licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/) ([full text](../LICENSES/CC-BY-4.0.txt)). The Lean files, Python checks, configuration and documentation use [Apache 2.0](../LICENSE). See [NOTICE](../NOTICE) for attribution.

[Repository overview](../README.md)
