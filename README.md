# Circuit lower bounds for MCSP

The Minimum Circuit Size Problem (MCSP) asks whether a Boolean function given by its truth table has a circuit with at most $s$ gates. Here both the circuit computing the function and the circuit testing the table may use all sixteen binary Boolean operations.

## Affine Decision Trees, Pseudorandomness and Randomized Circuit Lower Bounds for MCSP

[Arist Kojevnikov](https://orcid.org/0009-0008-3261-939X) · Version 0.1.0, 29 December 2026 · [DOI 10.5281/zenodo.25768906](https://doi.org/10.5281/zenodo.25768906)

[Paper (PDF)](dense/dense-mcsp.pdf) · [LaTeX source](dense/dense-mcsp.tex) · [Lean proofs](dense/lean/README.md) · [Results and reproduction instructions](dense/README.md) · [Citation](dense/CITATION.cff)

An exact affine decision tree evaluates a circuit by asking parities of the input. For a circuit with $g$ gates on $N$ bits, the paper bounds the probability that the tree asks many more than $(6N+g)/9$ questions. Theorem 4 gives a single explicit pseudorandom generator for both circuits of size $(3-\varepsilon)N$ and parity decision trees with up to $2^{(1-\varepsilon/9)N}$ leaves. For fixed $0<\varepsilon\le3$ the generator saves a linear number of seed bits and has exponentially small error.

For a truth table of length $D=2^n$ and threshold $s=\lfloor D/n\rfloor$, even an advantage of $2^{-D/n^{25}-1}$ over guessing on **every input** forces a randomized test to use more than $(3-11\lceil\log_2 n\rceil/n)D$ gates in the worst case for $n\ge2^{128}$. An exact majority of tests of size at most $(3-\varepsilon)D$ needs $2^{\Omega_\varepsilon(D/n)}$ votes.

The Lean development proves both maximum-size bounds of Theorem 1 and both integer-weight bounds of Corollary 7. The generator is outside the formalization. The [companion note](dense/vote.md) gives a margin bound for real weights.

## A Superlinear Circuit Lower Bound for the Minimum Circuit Size Problem

[Arist Kojevnikov](https://orcid.org/0009-0008-3261-939X) · Version 0.1.0, 1 January 2027 · [DOI 10.5281/zenodo.25897158](https://doi.org/10.5281/zenodo.25897158)

[Paper (PDF)](superlinear/superlinear-mcsp.pdf) · [LaTeX source](superlinear/superlinear-mcsp.tex) · [Lean proofs](superlinear/lean/README.md) · [Quantitative estimates](superlinear/constants.md) · [Results and reproduction instructions](superlinear/README.md) · [Citation](superlinear/CITATION.cff)

Let $N=2^n$, $0<c<1$, $m=\min(c,1-c)$ and $\lambda=2^{-272}$. Every deterministic circuit accepting all truth tables of circuit size at most $\lfloor cN/n\rfloor$ and rejecting all tables of size above $\lfloor(c+\lambda m)N/n\rfloor$ needs $\Omega(mN n^\sigma)$ gates for an absolute $\sigma>0$. The bound is uniform for $mn\ge B_*\log n$, including all fixed fractions $c$ for large $n$ (Theorem 1).

Appendix B treats verifiers with disjoint sets of accepting counts or residues and gives a corollary for randomized circuits with few distinct acceptance probabilities. Appendix C gives a common lower bound for several matrix minimization problems, even with row weights and the minimum vertex cover size fixed.

The [Lean proofs](superlinear/lean/README.md) cover Theorem 1, the sparse relation bound, Corollaries 4 and 5, the depth bounds in Appendix A.4 and the Hamming relaxation. They reuse the dense project's circuit model, counting bounds and lookup construction. The [quantitative note](superlinear/constants.md) explains how the proof selects a positive exponent. The [five Python scripts](superlinear/checks/) check finite examples.

## Licenses

The papers ([dense-mcsp.pdf](dense/dense-mcsp.pdf), [dense-mcsp.tex](dense/dense-mcsp.tex), [superlinear-mcsp.pdf](superlinear/superlinear-mcsp.pdf), [superlinear-mcsp.tex](superlinear/superlinear-mcsp.tex)) and the author's figures are licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/) ([full text](LICENSES/CC-BY-4.0.txt)). The Lean proofs, Python checks, configuration and accompanying documentation use [Apache 2.0](LICENSE). See [NOTICE](NOTICE) for attribution.
