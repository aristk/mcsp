# Affine Decision Trees, Pseudorandomness and Randomized Circuit Lower Bounds for MCSP

[Arist Kojevnikov](https://orcid.org/0009-0008-3261-939X) · Version 0.1.0, 29 December 2026 · [DOI 10.5281/zenodo.25768906](https://doi.org/10.5281/zenodo.25768906)

[Paper (PDF)](dense-mcsp.pdf) · [LaTeX source](dense-mcsp.tex) · [Lean proofs](lean/README.md) · [Votes and margins](vote.md) · [Finite checks](checks/)

Theorem 2 gives an exact affine decision tree for every circuit with $g$ binary gates on $N$ inputs. Each query asks a parity. On a uniform input the depth $L$ satisfies, for every integer $h>0$,

$$
\Pr[L>h]\le\exp\left(-\frac{\max(9h-6N-g,0)^2}{18h}\right).
$$

A distribution that gives each shallow leaf nearly its uniform probability or more fools the circuit. We use this principle twice.

- **Pseudorandomness.** For fixed $0<\varepsilon\le3$ and $0<\eta<1/9$, one polynomial-time generator fools circuits with at most $(3-\varepsilon)N$ gates and parity decision trees with at most $2^{(1-\varepsilon/9)N}$ leaves. It uses at most $N-(1/9-\eta)\varepsilon N$ seed bits and has error $2^{-\Omega_{\varepsilon,\eta}(N)}$ for sufficiently large $N$ (Theorem 4).
- **Randomized MCSP.** Theorem 3 puts all the probability on positive truth tables. The same distribution works for every deterministic test in a randomized circuit. Even a very small advantage over guessing on every input then gives a size lower bound.

## What a small advantage rules out

For $D=2^n$ and $s=\lfloor D/n\rfloor$, suppose an exact integer threshold vote decides MCSP. The top gate is free. If every test has at most $(3-\varepsilon)D$ gates for fixed $0<\varepsilon\le3$, the total absolute weight must be at least $2^{\Omega_\varepsilon(D/n)}$ (Corollary 7). For majority this counts votes with repetitions. Section 1.2 gives an exact polynomial-size majority of logarithmic-size tests for Element Distinctness. For the same function, [Weis, Theorem 1.2](https://github.com/danielweis/list-distinctness-circuits) gives a superlinear deterministic circuit lower bound conditional on Claim 1.1. The majority construction is unconditional.

## Bounds for dense MCSP

An inner circuit computes the table from an $n$-bit address. An outer test decides whether an inner circuit with at most $s$ gates exists. Both may use all sixteen binary operations. A randomized test draws a circuit independently of the input. Write $G$ for its size and $g_{\max}$ for the largest size drawn with positive probability. For $n\ge 2^{128}$, put $w=\lceil\log_2 n\rceil$. Each error bound applies on **every** input. Table 1 compares the results with [Kavanagh](https://doi.org/10.83249/mtvv-4e94) at a common threshold.

| Inner size threshold $s$ | Error at most | Lower bound on the test | Result |
| --- | --- | --- | --- |
| $\lfloor D/n\rfloor$ | $1/2-2^{-D/n^{25}-1}$ | $g_{\max}>(3-11w/n)D$ | Theorem 1 |
| $\lfloor 0.99935D/n\rfloor$ | $1/2-2^{-D/(2^{1000}n)-1}$ | $g_{\max}>2.994149999D$ | Theorem 1 |
| $\lfloor 0.99935D/n\rfloor$ | $2^{-0.000649D}$ | $\mathbb E G>3.00274145D$ | Theorem 14 |
| $\lfloor 0.99974778D/n\rfloor$ | $2^{-0.00025221D}$ | $\mathbb E G>3.00306199D$ | Theorem 14 |
| $\lfloor 0.9996728D/n\rfloor$ | $2^{-0.00032719D}$ | $\mathbb E G>3.00313243D$ | Theorem 14 |
| $\lfloor D/n\rfloor$ | $2^{-(\log_2 n-9)D/n}$ | $\mathbb E G>(3+0.3243\sqrt{\log_2 n/n})D$ | Theorem 14 |

The first two bounds apply at error $1/3$. The last four include exact decision. Corollary 17 gives bounds for all thresholds from $\lfloor D/n\rfloor$ through $\lfloor D/(n-\log_2 n+2)\rfloor$.

## Reading guide

- **Sections 2–5.** Theorem 1 combines an exact affine decision tree with a distribution on positive tables. Table 2 and Figure 2 give the cases and a worked example of the tree construction. Table 3 collects the rank parameters. Figures 4 and 5 show how §5.5 shares gates across the outputs of a row to increase the codimension covered at $\lfloor D/n\rfloor$.
- **Sections 3, 4 and 6.4.** For the generator in Theorem 4, go from the affine tree and the rank construction directly to §6.4. You can skip the distribution on positive tables in §5. Section 6.4 also explains which parameters follow from known condensers and how Lemma 9 supplies the linear gate bound for generating all outputs.
- **Sections 6.1–6.3.** The same tree gives an affine partition for counting satisfying inputs and a correlation bound for any affine extractor. Section 6.3 compares this with a separate argument using rectangle extractors.
- **Section 7 and Appendix A.** The expected-size bounds use a separate biased split (Lemma 15). Figure 6 guides the choice of question, Table 4 lists the margins and Table 5 breaks down the losses on the two answers in §A.7. Theorem 1 and Section 6 are independent of this split.
- **Section 2.2 and [companion note](vote.md).** The paper proves both integer-weight bounds. The note derives a margin bound for real coefficients from the same pair of distributions.

## Lean formalization

[MainWide.lean](lean/DenseMcsp/MainWide.lean) and [MainUncond.lean](lean/DenseMcsp/MainUncond.lean) prove the first two rows, including their error-$1/3$ cases. [VoteResults.lean](lean/DenseMcsp/VoteResults.lean) proves both parts of Corollary 7. The proofs use the exact affine tree of Theorem 2, the distribution of Theorem 3 and the sharper codimension bound of §5.5. The running time of the tree construction, the generators of Theorem 4 and §6.4, the biased split in Appendix A and the expected-size bounds of Theorem 14 are outside the formalization.

The [Lean guide](lean/README.md#build) gives the build and axiom audit commands for Lean 4.37.1.

## Build and check the paper

Run the commands below from `dense/`. The single source includes the figures. Build it with Tectonic 0.17.0 or run pdfLaTeX (tested with TeX Live 2026) until references settle.

```sh
tectonic dense-mcsp.tex
```

For a pdfLaTeX build from a clean directory, three passes suffice.

```sh
set -e
for pass in 1 2 3; do
    pdflatex -no-shell-escape -halt-on-error dense-mcsp.tex
done
```

Appendix B links to [this repository](https://github.com/aristk/mcsp) and identifies the verification files by the first 16 hexadecimal digits of the SHA-256 digest of [SHA256SUMS](SHA256SUMS). Compare the first command's output with the paper. The second verifies the Lean sources, pinned configuration and Python checks.

```sh
shasum -a 256 SHA256SUMS
shasum -a 256 -c SHA256SUMS
```

The scripts use the Python standard library (tested with 3.9.6 and 3.12.16). Keep assertions enabled.

```sh
set -e
for script in checks/check_*.py; do
    python3 -B "$script"
done
```

| Script | Scope |
| --- | --- |
| [check_split.py](checks/check_split.py) | Signed gates, source exchanges and fair splits in §3 |
| [check_law.py](checks/check_law.py) | A two-row, two-column model of §5, including the order of conditioning and the need for full rows |
| [check_lookup.py](checks/check_lookup.py) | Row decoder, masks, selector wiring and reuse across columns in §5.5, with exact checks of block rounding |
| [check_bias.py](checks/check_bias.py) | Marks and price changes in Appendix A, including the two-gate replacement and tight examples in A.7 and the fair question in A.9(v) |
| [check_accurate.py](checks/check_accurate.py) | Rational inequalities and numerical margins in §7 and Appendix A, including the change of measure |
| [check_count.py](checks/check_count.py) | Small circuit descriptions, the coefficient in §6.3 and all three gains in Corollary 17 |
| [check_vote.py](checks/check_vote.py) | Element Distinctness in §1.2, the sampler and the numerical inequalities in §2.2 |

Appendix B describes the domains of all seven checks. The proofs in the paper are independent of these finite computations.

The paper (LaTeX, PDF and the author's figures) is licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The code, configuration and documentation use [Apache 2.0](../LICENSE). See [NOTICE](../NOTICE) for attribution.

[Repository overview](../README.md)
