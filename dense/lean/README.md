# Lean proofs for dense MCSP

Arist Kojevnikov · [Paper](../dense-mcsp.pdf) · [Apache License 2.0](../../LICENSE) · [Notices](../../NOTICE)

The library proves both worst-case bounds of Theorem 1 of [Affine Decision Trees, Pseudorandomness and Randomized Circuit Lower Bounds for MCSP](../dense-mcsp.pdf) for $n\ge 2^{128}$, $D=2^n$ and $w=\lceil\log_2 n\rceil$. For the stated success probability on each input, the circuit distribution must assign positive mass to a circuit larger than the indicated bound. The statements quantify over every ordering of the truth table.

| Threshold | Lower bound on $g_{\max}$ | Theorem in `DenseMcsp` | At error $1/3$ |
| --- | --- | --- | --- |
| $\lfloor D/n\rfloor$ | $(3-11w/n)D$ | [`main_three_wide_unconditional`](DenseMcsp/MainWide.lean) | `main_three_third_wide_unconditional` |
| $\lfloor 0.99935D/n\rfloor$ | $2.994149999D$ | [`main_dense_unconditional`](DenseMcsp/MainUncond.lean) | `main_dense_third_unconditional` |

The four theorems use only the assumptions on the input length, circuit model and success probabilities in Theorem 1. The proof of the first row uses the shared lookup of §5.5. The ordinary lookup gives the weaker $(3-28w/n)D$ bound at the same threshold in `main_three_unconditional` and `main_three_third_unconditional`.

## Build

The [toolchain](lean-toolchain) and [manifest](lake-manifest.json) pin Lean and Mathlib to v4.37.1. From `dense/lean/`, fetch the Mathlib cache on a fresh checkout, build [the library](DenseMcsp.lean) and run the [axiom audit](Audit.lean).

```sh
lake exe cache get
lake --log-level=error build
lake env lean Audit.lean
```

The log level limits output because Lake 4.37.1 repeats module warnings from the `Research` dependency for downstream imports. Use `lake build` for the full log. To replay the library with the kernel checker, run `lake env leanchecker DenseMcsp`.

The audit prints the axiom lists of selected results, then checks every theorem in the imported `DenseMcsp` modules, including private lemmas. It fails on any local axiom or any dependency beyond `propext`, `Classical.choice` and `Quot.sound`. The current build checks 2257 theorems across 142 modules.

Check the signatures as well as the axiom lists. For example, [`main_three_wide`](DenseMcsp/ThresholdWide.lean) takes `ExactTree` and `WideLaw` as proof arguments. Proof arguments do not appear in `#print axioms`. [`main_three_wide_unconditional`](DenseMcsp/MainWide.lean) supplies both proofs.

## Correspondence with the paper

[Statements.lean](DenseMcsp/Statements.lean) defines `ExactTree` and `CommonLaw`. [ThresholdWide.lean](DenseMcsp/ThresholdWide.lean) defines `WideLaw`. The running time of the tree construction, the generators of Theorem 4 and §6.4, the biased split of Lemma 15 in Appendix A and the expected-size bounds of Theorem 14 are outside this formalization.

| Paper | Declaration in `DenseMcsp` |
| --- | --- |
| Theorem 2, existence and depth bound | [`exactTree`](DenseMcsp/ExposeFinal.lean) |
| Theorem 3, rarity of positive tables | [`rare_bound`](DenseMcsp/CountRare.lean) |
| Theorem 3, both conclusions with the parameters of §5 | [`commonLaw`](DenseMcsp/CommonLawProof.lean) |
| Inequality `eq:transfer` | [`expected_tail`](DenseMcsp/Transfer.lean) |
| Lemma 5 | [`transfer`](DenseMcsp/Transfer.lean) with `exactTree` |
| Corollary 6 | [`variable_threshold`](DenseMcsp/Threshold.lean) with `exactTree` and `commonLaw` |
| §5.5, `eq:wide-rho` | [`wideLaw`](DenseMcsp/CommonLawWide.lean) |
| Corollary 7(i), fixed $\varepsilon$ | [`Vote.vote_fixed`](DenseMcsp/VoteResults.lean) |
| Corollary 7(ii), explicit bound | [`Vote.vote_three_wide`](DenseMcsp/VoteResults.lean) |
| Lemma 9, rank construction at the parameters of §5 | [`lemma9_inst'`](DenseMcsp/Lemma9Inst.lean) |
| [Real-weight margin](../vote.md), general law and dense MCSP | [`tree_bias`, `Vote.margin` and `Vote.margin_mcsp`](DenseMcsp/Margin.lean) |

## Integer votes and real weights

[Vote.lean](DenseMcsp/Vote.lean) proves `Vote.sampler` for signed integer weights. Its general bound `Vote.vote` uses `ExactTree` and `CommonLaw`. [VoteResults.lean](DenseMcsp/VoteResults.lean) proves both parts of Corollary 7 with the tree and distribution proofs supplied. In particular `Vote.vote_three_wide` allows $(3-11w/n)D$ gates per test. The sampler can spend one additional gate to complement an output.

[Margin.lean](DenseMcsp/Margin.lean) bounds the difference between a test's acceptance probabilities under the positive law and the uniform law (`tree_bias`). Conditioning the uniform law on negative tables changes the probability by at most the uniform mass of positive tables (`Vote.conditioning`). The bound on separation by a real linear combination follows for any suitable law in `Vote.margin`. The specialization `Vote.margin_mcsp` uses `commonLaw` at the parameters of §5. See the [companion note](../vote.md) for the argument and the distinction between weight and margin.

## What is proved for `ExactTree`

The tail bound from the end of §3 is complete (`DenseMcsp/Tail.lean`). `tail_bound` proves the inequality `eq:tail` for a tree with credits: every question carries a number $d\in[-3,3]$, its answers receive $9\mp d$, and the credits of all questions on a path except the last one sum to at most $B=6N+g$ (`CTree.Budget`). Helper facts are `halves` (a question that varies on a cell halves it) and `CTree.mgf` (the exponential moment).

The combinatorial part of §3 is `StepLemma` in [Assembly.lean](DenseMcsp/Assembly.lean), proved as `DenseMcsp.stepLemma` in [ExposeFinal.lean](DenseMcsp/ExposeFinal.lean). For every plan with a non-affine output on a cell, it gives a fragment of questions (`Frag`). At each leaf the remaining price plus the credits of the questions asked is at most the initial price. A question with number $d\in[-3,3]$ gives credits $9-d$ and $9+d$. The two-question step in Figure 1 uses nested questions with accumulated credits.

Plans (`DenseMcsp/Plan.lean`) are syntactic: numbered nodes, a source (price 6), an ordinary gate (1), a private gate (6) and a copy of a literal (0). Removing a signal replaces its node by a copy, so nothing is renumbered. `Plan.initial T` stores the inputs and runs the circuit; its price is at most $6N+g$. `exactTree_of_step` proves that `StepLemma` for all circuits implies `ExactTree`. The assembly is an induction on the price: `final_tree` finishes a plan with an affine output and `frag_tree` places the subtrees at the leaves of a fragment.

## The circuit model

The circuit model, truth tables and `MCSP` come from [Research.Foundations.B2](https://github.com/jwekavanagh/randomized-mcsp-circuit-lower-bounds/blob/dcf6f821932d84d6161cbb7a97b8e859e6576989/Research/Foundations/B2.lean) in Kavanagh's release v1.0.0 (Apache 2.0). The lookup construction also imports `Research.Circuits.LookupBank` and `Research.Circuits.MultiLookup` from the same commit. The outer circuit reads the table $x$ in an arbitrary order `order : Fin (2^n) ≃ Bits n`. A randomized circuit is a finite family `coins` with weights `q`. The statement "$g_{\max} > B$" is written as the existence of a draw of positive weight whose gate count exceeds $B$.

[Bank.lean](DenseMcsp/Bank.lean) adapts the proof in [MultiLookup.lean](https://github.com/jwekavanagh/randomized-mcsp-circuit-lower-bounds/blob/dcf6f821932d84d6161cbb7a97b8e859e6576989/Research/Circuits/MultiLookup.lean) for the subset banks in §5. [Bank.lean](DenseMcsp/Bank.lean) and [WideMask.lean](DenseMcsp/WideMask.lean) adapt inductions from [LookupBank.lean](https://github.com/jwekavanagh/randomized-mcsp-circuit-lower-bounds/blob/dcf6f821932d84d6161cbb7a97b8e859e6576989/Research/Circuits/LookupBank.lean) to build sets of signals and XOR words. The [notice](../../NOTICE) credits the original code.

A cell of codimension at most $h$ is written as the solution set of a system of at most $h$ affine equations (`System`, `InCell`). This is equivalent to the formulation in the paper. A nonempty solution set of $k$ equations has codimension at most $k$, and a cell of codimension $q$ is given by $q$ equations. The equivalence itself is not proved in Lean. The polynomial running time of the tree construction in `ExactTree` is not part of the statement.

## Cases of `StepLemma` (§3.3)

Each case is a separate theorem of the form "under these hypotheses on a minimal plan `Minimal E φ P` there is a fragment `Frag φ P E 0`". Minimality (`Ops.lean`) is minimality of the pair (price, number of private gates). It replaces the normalization rules of the paper: any rewrite that lowers the pair contradicts `Minimal.improve`. Replacing several nodes at once is `Plan.over` (`Over.lean`), removing a dead node is `dead_plan` (`Dead.lean`), and folding a source into its only reader is `fold_plan` (`Fold.lean`).

| Case in the paper | Theorem | Credits |
|---|---|---|
| a source with a private reader | `case_source_priv` (`CaseSource.lean`) | 12, 6 |
| a source (or an argument of a product) with at least three ordinary readers | `case_source_readers` (`CaseReaders.lean`) | 9, 9 |
| a sum of sources with two ordinary readers or a gate over $x,y$ | `case_shared_sum`, `case_product_xor` (`CaseSum.lean`) | 9, 9 |
| a sum with a private AND reader | `case_sum_priv` (`CaseSumPriv.lean`) | 12, 6 |
| a product with a reader of the product | `case_product_reader` (`CaseProduct.lean`) | 9, 9 |
| a product, distinct readers, an ordinary reader of $\Pi$ | `case_distinct_ordinary` (`CaseDistinct.lean`) | 10, 8 |
| a product, distinct readers, private XOR readers of $\Pi$ | `case_distinct_xor` (`CaseDistinctXor.lean`) | 9, 9 |
| a product, the same AND reader of both sources | `case_two_ands` (`CaseLine.lean`): a question about the line through two corners of the square | 12, 6 |
| a product, distinct readers, a private AND reader of $\Pi$ | `case_distinct_and` (`CaseDistinctAnd.lean`), with the second question justified by `Minimal.second_varies` | 9, 9 then 6, 12 |

**Scope of the ordinary-reader case.** [`case_distinct_ordinary`](DenseMcsp/CaseDistinct.lean) uses the integer price in [Plan.lean](DenseMcsp/Plan.lean). Blocking the product saves 10 and passing saves 8. This proves the fair step in §3.3. Appendix A.7 of the paper requires a different price with marked gates, biased answers and a bound of $(2+\kappa)p$ on the mean loss in correction units. That argument is outside this formalization. [check_bias.py](../checks/check_bias.py) tests finite examples.

## How the cases fit together

`Inline.lean` provides `Plan.inl`, which resolves every literal through the copy nodes. It keeps the length, the price and the number of private gates, and preserves minimality (`inl_minimal`) and fragments (`Frag.of_inl`). No instruction of the inlined plan reads a copy (`inl_no_lit_reader`), so the readers of a signal in `P.inl` are counted correctly.

[Reduction.lean](DenseMcsp/Reduction.lean) reduces `StepLemma` to a statement about minimal plans without readers of copies via `stepLemma_of_minimal` and `minimalStep_of_inl`. For such a plan `P` on a nonempty cell with a non-affine output, `dispatch` in [ExposeFinal.lean](DenseMcsp/ExposeFinal.lean) constructs `Frag φ P E 0`.

`Normal.lean` derives normalization facts from minimality: every gate and every private gate is an XOR or an AND up to complements, the arguments of a gate are references to distinct nodes, the argument of a private gate is a reference, and every node with a positive price is read.

`Affine.lean` shows that a plan made of sources, copies and XOR gates has an affine output (`final_of_xor_nodes`); hence a minimal plan with a non-affine output on the cell contains a private gate or an AND gate (`Minimal.exists_and_priv`), which starts the scan for the chosen gate.

`Reorder.lean` proves `Plan.reorder`: if the nodes of a plan-like structure have an injective rank that increases along every reference, they can be renumbered by rank into a valid plan with the same length, price, number of private gates and computed function. This is the renumbering that `expose` needs when it moves recovery nodes after the new sources.

[ExposeTree.lean](DenseMcsp/ExposeTree.lean) and [ExposeList.lean](DenseMcsp/ExposeList.lean) describe trees of ordinary XOR gates over labelled leaves. `XTree.value` gives the value at the root as a constant plus the sum of the leaf labels. By `XTree.length_gates` a tree with $m$ leaf occurrences has $m-1$ gates. `exists_reduced` keeps one copy of each leaf of odd multiplicity, preserving the sum without increasing the length. This lets the exposure argument handle repeated leaves.

`ExposeAcyclic.lean` gives a rank from the absence of cycles (`Acyclic`, `rankOf`), so that a rewrite has to show only that it creates no cycle; `Plan.reorder_acyclic` renumbers such a structure into a valid plan and returns the renumbering `pos`. `ExposeRecover.lean` is the rewrite itself, for structures that are bounded, acyclic and have a valuation at every input (`Plan.Good`): `Recover` holds the data (root `r` of a tree, one of its sources `u`, the dead interior `D`, the other summed sources `zs`), `recoverPlan` stores `r` as a source, recomputes `u` by a chain of gates and empties `D`, and `Recover.good`, `Recover.computes`, `Recover.price_le`, `Recover.nPriv_le` and `Recover.transport` show that it keeps the computed function and does not raise the price or the number of private gates. `ExposeInstance.lean` derives `Recover` from a tree of single-use XOR gates over sources (`Recover.of_tree`), with repeated leaves cancelled by `exists_reduced`. `ExposeTwo.lean` composes two rewrites for the two stored arguments of the chosen gate (`Recover.lift`) and renumbers: `expose_one` and `expose_two`.

`ExposeScan.lean` builds the trees: if every node before `k` is a source or a single-use XOR gate (`SingleXor`), then under every node below `k` there is an `XTree` with pairwise distinct interior nodes that are read only inside the tree (`exists_tree`, `TreeInv`).

`ExposeMerge.lean` gives the facts behind "each reduced list is nonempty" and "the two reduced lists differ": in a minimal plan no node of positive price is constant on the cell (`Minimal.not_const`) or equals an earlier node up to a complement (`Minimal.not_twin`); `lsum_eq_of_members` says that repetition-free lists with the same members have the same sum.

`ExposeLits.lean` (`zero_lits`) replaces the dead copies of a plan by constants, so that they are no longer counted as readers. `ExposeChosen.lean` defines the stopping nodes of the scan (`Special`), shows that the scan stops when the output is not affine (`exists_chosen`), that every non-copy node before the chosen one is a source or a `SingleXor` gate (`before_chosen`), and that a tree lies under each of them (`trees_below_chosen`).

`ExposeBridge.lean` connects the trees to the rewrite: `tree_data` gives the odd leaves of a tree under a gate (a nonempty list, by `Minimal.not_const`), `trees_differ` shows that two gate roots cannot have the same odd leaves (`Minimal.not_twin`), and `expose_arg` runs `expose_one` on one stored argument `p` of the chosen gate, avoiding the second argument `a`, and states the result as `Exposure`. When both arguments of the chosen gate are gates, `expose_pair` exposes both with `expose_two` (`expose_pair_aux` picks an odd leaf of one tree that is not an odd leaf of the other, using `trees_differ`).

`ExposeNorm.lean` renormalizes after an exposure: `Minimal.of_le` (a plan that is no worse than a minimal one is minimal), `normalize` (a minimal plan becomes one of the same price in which every copy is the constant `false` and no instruction reads a copy, keeping the sources) and `Frag.of_price_le` (a fragment of the new plan is a fragment of the old one).

`ExposeOrder.lean` (`Minimal.order_gate`) puts the arguments of a gate in increasing order (swapping the operation) at the same price. `ExposeDispatch.lean` starts the dispatcher: `expose_args` exposes both arguments of the chosen gate; `dispatch_priv` handles a chosen private gate (via `case_source_priv`) and `dispatch_xor` an XOR gate with two distinct readers (via `case_shared_sum` and `case_sum_priv`), in both cases after exposing, renormalizing and ordering.

`ExposeReaders.lean`, `ExposeVary.lean` and `ExposeAnd.lean` sort the readers of the sources and of the chosen AND gate: the output of a non-final plan is not a source (`out_not_src`), a source read by a gate has another reader (`Minimal.source_other_reader`, by `fold_plan`), a second source varies on both halves of the cell cut by the first (`Minimal.second_varies`), and `and_core` applies the case theorems (`case_source_priv`, `case_source_readers`, `case_two_ands`, `case_product_xor`, `case_sum_priv`, `case_product_reader`, `case_distinct_*`). `dispatch_and` exposes the arguments of a chosen AND gate. `ExposeFinal.lean` runs the scan: `dispatch` finds the chosen gate (private, AND, or XOR with two readers) and applies `dispatch_priv`, `dispatch_and` or `dispatch_xor`; this gives `minimalStep`, `stepLemma` for every function, and `exactTree` unconditionally.

## The distributions in Sections 4–5

The counting argument for $U(Y)\le\alpha^2$ uses `CountDesc`, `CircuitSLP`, `CircuitDesc` and `CountRare`. The construction of $\nu$ uses [`lemma9_inst'`](DenseMcsp/Lemma9Inst.lean) at the paper's parameters, [`nu_from_seeded`](DenseMcsp/NuSeeded.lean), and the estimates `gate_count_le` and `Lay.alpha_le` in [LawNum.lean](DenseMcsp/LawNum.lean). [CommonLawNu.lean](DenseMcsp/CommonLawNu.lean) chooses the layout and [CommonLawProof.lean](DenseMcsp/CommonLawProof.lean) assembles `commonLaw`.

For the larger codimension bound at $\sigma=1$, [`wide_core`](DenseMcsp/WideFinal.lean) constructs the shared lookup and [`WP.wide_cost_le`](DenseMcsp/WideCost.lean) bounds its cost. [CommonLawWide.lean](DenseMcsp/CommonLawWide.lean) combines the construction with [`nu_from_seeded_wide`](DenseMcsp/NuSeededWide.lean) and [`gate_count_wide`](DenseMcsp/GateCountWide.lean) to prove `wideLaw`.
