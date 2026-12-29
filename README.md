# Circuit lower bounds for MCSP

The Minimum Circuit Size Problem (MCSP) asks whether a Boolean function given by its truth table has a circuit with at most $s$ gates. Here both the circuit computing the function and the circuit testing the table may use all sixteen binary Boolean operations.

## Affine Decision Trees, Pseudorandomness and Randomized Circuit Lower Bounds for MCSP

[Arist Kojevnikov](https://orcid.org/0009-0008-3261-939X) · Version 0.1.0, 29 December 2026 · [DOI 10.5281/zenodo.25768906](https://doi.org/10.5281/zenodo.25768906)

[Paper (PDF)](dense/dense-mcsp.pdf) · [LaTeX source](dense/dense-mcsp.tex) · [Lean proofs](dense/lean/README.md) · [Results and reproduction instructions](dense/README.md)

An exact affine decision tree evaluates a circuit by asking parities of the input. For a circuit with $g$ gates on $N$ bits, the paper bounds the probability that the tree asks many more than $(6N+g)/9$ questions. Theorem 4 gives a single explicit pseudorandom generator for both circuits of size $(3-\varepsilon)N$ and parity decision trees with up to $2^{(1-\varepsilon/9)N}$ leaves. For fixed $0<\varepsilon\le3$ the generator saves a linear number of seed bits and has exponentially small error.

For a truth table of length $D=2^n$ and threshold $s=\lfloor D/n\rfloor$, even an advantage of $2^{-D/n^{25}-1}$ over guessing on **every input** forces a randomized test to use more than $(3-11\lceil\log_2 n\rceil/n)D$ gates in the worst case for $n\ge2^{128}$. An exact majority of tests of size at most $(3-\varepsilon)D$ needs $2^{\Omega_\varepsilon(D/n)}$ votes.

The Lean development proves both maximum-size bounds of Theorem 1 and both integer-weight bounds of Corollary 7. The generator is outside the formalization. The [companion note](dense/vote.md) gives a margin bound for real weights.

## Licenses

The [paper](dense/dense-mcsp.pdf), its [LaTeX source](dense/dense-mcsp.tex) and the author's figures are licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/) ([full text](LICENSES/CC-BY-4.0.txt)). The Lean proofs, Python checks, configuration and accompanying documentation use [Apache 2.0](LICENSE). See [NOTICE](NOTICE) for attribution.
