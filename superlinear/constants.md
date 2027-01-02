# Which constants determine the exponent?

This note gives a quantitative version of the argument in §§6–13 of *A Superlinear Circuit Lower Bound for the Minimum Circuit Size Problem*. All logarithms are binary. The finite estimates linked below have Lean proofs. [Main.bounds](lean/SuperlinearMcsp/Main.lean) uses the eventual value of the denominator in §5 to prove the sparse and MCSP bounds with a common exponent $\sigma_0$. The row classes in Appendix A.4 cost a factor of order $\log n$. [Main.counted_parity](lean/SuperlinearMcsp/Corollary4.lean) absorbs this loss by taking $\sigma=\sigma_0/2$, which also works in Theorem 1 and Corollary 5.

**Conclusion.** The transfer to routing works at each individual length. The power cost admits the explicit choice $\beta=1+2^{-34}$ with a contraction $\rho=1-2^{-40}$. A single admissible routing test at length $H_0$ gives a candidate exponent $1/(2^{27}H_0)$ for the sparse lower bound. If no such test exists, the routing lower bound itself gives exponent $2^{-44}$. Deciding between the two alternatives, or bounding the first admissible $H_0$ in advance, is the outstanding step for a numerical unconditional exponent.

## 1. Direct transfer at one length

For $k=2^h$, take $e=\lceil(\log h)/2\rceil$, $t=16^e$ and $H=h+4e-1$. Then $L=2^H=tk/2$ and $h^2\le t<16h^2$. For $h\ge256$ we have $t^2\le k/2$ and $h\le H\le h+2\lfloor\log h\rfloor+3$. Write $I=C(S+kw)$ for an upper bound on the nonrecursive work per instance. Sixteen parent instances give $16\cdot4$ transfers of length $k/64$, which make one child of length $k$. For the cost $U_j$ of a batch of $16^j$ instances this gives

$$
 U_0\le Ih^2,\qquad U_{j+1}\le I16^{j+1}+U_j,\qquad
 15U_e+16I\le16It+15U_0.
$$

The last inequality follows by induction. Since $U_0\le It$, each batch costs at most $31It/15$. See [SingleBatch.lengths and total](lean/SuperlinearMcsp/SingleBatch.lean). The four-list test uses 600 calls. The [row construction](lean/SuperlinearMcsp/MatchingCosts.lean) admits $C=80\,000\,000$. Nine batches, the [sorting operations](lean/SuperlinearMcsp/MatchingSortCost.lean) costing at most $512tkw$ and the primary bits costing at most $2tkw$ give a routing test of cost at most $C_t t(S+kw)$, where

$$
 C_t=9\cdot(31/15)C+512+2=1\,488\,000\,514.
$$

[MatchingBatch.transfer](lean/SuperlinearMcsp/MatchingTransfer.lean) proves this for an arbitrary parity test, independently of other lengths. The earlier [five-list proof](lean/SuperlinearMcsp/ParityTransfer.lean) uses two recursive calls and a larger batch. Its constants belong to that construction.

In particular, put $\nu=\lfloor\log H\rfloor$. For any positive integer $A$, once $\nu\ge8A(\lfloor\log(4C_t)\rfloor+1)$, the implication

$$
S+kw\le kh\,2^{\lfloor(\log h)/(8A)\rfloor+1}
\quad\Longrightarrow\quad
\text{routing cost}\le LH\,2^{\lfloor\nu/(4A)\rfloor}
$$

holds by multiplication. See [MatchingBatch.one_length and route](lean/SuperlinearMcsp/MatchingTransfer.lean). Section 7 of the paper then fixes one first test if one exists. Section 5 below gives the two possible exponents in terms of integer budgets.

## 2. A rational price bound, including rounding

[Section 11.1 of the paper](superlinear-mcsp.pdf#page=19) uses one tangent estimate for all ratios of the two widths. [ReviewPrice.two_rows](lean/ShortProofs.lean) checks that argument. The proof below gives the same constants by splitting into two cases, as in [Price.two_rows](lean/SuperlinearMcsp/Price.lean).

Put $u=2^{-34}$, $\beta=1+u$, $\xi=1-u/32$. For $24\le v\le2^{17}$, $t=\lfloor\min(a,b)/v\rfloor$, let $(x,y,z,r)$ be either row of Lemma 11. Then

$$
\frac{(4/3)^u(x^\beta+y^\beta)+2^u z^\beta+2^{-u}r^\beta}{2}
\le \xi(a^\beta+b^\beta)+2^{60}.
$$

The paper's value of $v$ fits since $v\le 24\cdot 2^{12}$ and there are at least $2^{24}$ subsets of size $2^{12}$ in a universe of size $2^{24}$.

For $s=a+b\ge 2^{30}$ divide all the widths and $t$ by $s$, keeping their letters. Both rows satisfy

$$
x+y+z\le1,\quad r\le1,\quad x+y+z+r\le2-t,\quad z\le24t.
$$

Use $c^u\le1+u(c-1)$ and $x^\beta\le x$ on $[0,1]$ for the width factor. Twice the normalized cost is bounded by

$$
(1-u/2)(2-t)+(5u/6)\cdot 1+(2u/3)\cdot24t
\le 2-u/6-t/2.
$$

For the denominator use $x^\beta\ge x-u(1-x)$, so $a^\beta+b^\beta\ge1-u$. If $\min(a,b)>1/4096$ then $t\ge1/(4096v)-1/s\ge2^{-30}\ge4u$, which suffices. Otherwise take $a\le1/4096$ by symmetry of the denominator. Apply the lower tangent to $64a$ and use $64^u\le1+63u$ with $a^\beta\le a$ to get

$$
 a^\beta\ge a-u(63a+1/64),\qquad
 a^\beta+b^\beta\ge 1-u/32.
$$

Now $1-u/12\le(1-u/32)^2$. For $0\le s<2^{30}$ normalize by $2^{30}$ instead. The four inequalities above still hold and the unnormalized cost is at most $(2^{30})^\beta\le2^{60}$. See [Price.two_rows](lean/SuperlinearMcsp/Price.lean). In §11.4 at least half the cost is bichromatic up to an additive error. Hence $\rho=(1+\xi)/2=1-2^{-40}$.

## 3. A finite sufficient condition for degree restoration

Write $M=2^{40}$. Call $H_0$ admissible when $\ell=\lfloor\log H_0\rfloor\ge2^{50}$ and an exact parity routing test on $L_0=2^{H_0}$ slots has total cost at most $L_0H_0 B_0$ for

$$
q=\lfloor\ell/2^{43}\rfloor,\qquad B_0=2^q.
$$

The test cost includes its input bits. For each fixed length this condition is a finite decision problem. One can enumerate circuits up to the cap and test their values on every input by summing their private assignments. Computational feasibility is immaterial here.

### Restoration constants

Write $D$ for the graph size $D_0=L_0 b$ of [§12](superlinear-mcsp.pdf#page=21), following the Lean notation. Use $d_0$ for the first power of two at least eight and strictly above the maximum degree after restoration, as in §13. The following loose bounds suffice.

* A parity test of total cost $s$ needs at most $32s$ factor vertices for $s\ge1$. There are at most $s$ gates, $s$ input sources and $2s+1$ uses, with at most one split per use. One unary termination per unused source and an output test fit in this allowance. The two shift tests in §12.1 each have cost at most $2DB_0$. Intermediate bit equalities, fixed bits and boundary proxies use at most another $16DB_0$ vertices. Reserve the two boundary vertices per position and spread the rest evenly. Each position has fewer than $512B_0$ vertices and thus at most $2^{11} B_0$ incident wire ends. The simultaneous shifts reuse this topology.
* Use two copies of that graph and two degree-96 balancing graphs. The rounded degree satisfies $d_0\le2^{16}B_0$. The expansion hypotheses on the latter graphs are those of Appendix A.3. The size threshold above is more than sufficient for its union bounds. The cut failure probability is at most $\sum_{j\ge1}4^{-j}=1/3$. The sum bounding the failure of the other property is dominated by the geometric series starting at index two with ratio $2^{48}3^{12}D^{-11}<1/4$.
* In §12.2 put $l=\beta/(\beta-1)=2^{34}+1$. The positive-part Sobolev constant is at most $10l\,96^{1/\beta}$ by division in the displayed inequality there. Combining the two parts about a median preserves this constant. The centered load has $\ell_\beta$ norm at most twice the original norm. The resulting coefficient for the power cost of a balancing flow is at most $(1920l)^\beta<2^{92}$.
* For $E=\sum_{i,j}w_{ij}^\beta$, the two balancing costs are at most $2^{93}D^{\beta-1}E$. The two uniform legs together have at most $2^{12} B_0D$ edges, each of width $S/D$, $S=\sum w_{ij}$. By $S^\beta\le D^{2(\beta-1)}E$ the total fractional cost is at most $2^{94}B_0D^{\beta-1}E$. Round down all but the last route of each demand and assign the remainder to that route. The number of routes and the sizes of the padding multipliers depend only on $D$. Hence all widths increase by at most $O_D(1)$. Applying $(x+y)^\beta\le2(x^\beta+y^\beta)$ gives a coefficient at most $2^{95}B_0$. Minimizing the sum of the integer parts of the edge costs adds at most one unit per edge. This proves $K_0\le 2^{100}B_0$ with room to spare. [DirectRounding.choose](lean/SuperlinearMcsp/DirectRounding.lean) handles exact demands and the padded cost for a finite route system.

[Flow.balancing](lean/SuperlinearMcsp/FlowBudget.lean) verifies the $2^{92}$ estimate by minimizing the dual objective in the vertex potentials. It uses the looser coefficient $2(3840l^2)^\beta$ and proves this is still at most $2^{92}$. An alternative construction, [Templates.library](lean/SuperlinearMcsp/Templates.lean), verifies that the passage from fractional templates to arbitrary integer demands costs a factor of at most 64 plus a library-dependent additive term. [Flow.restoration](lean/SuperlinearMcsp/Restoration.lean) combines the path decomposition and the integer templates to get the leading coefficient $2^{100} B_0 D^{\beta-1}$, given the expansion and a shift graph with at most $2^{11} B_0 D$ edges. [Flow.from_feasible](lean/SuperlinearMcsp/PhysicalBook.lean) now supplies this graph and the expanding permutations directly from a feasible test. The [binary network](lean/SuperlinearMcsp/FactorCircuit.lean) adds four cells per gate and uses at most five new internal wires per gate. [The placement](lean/SuperlinearMcsp/ShiftBudget.lean) allows $64B_0+2$ cells per site for a uniform leg. [The degree calculation](lean/SuperlinearMcsp/RestoredGraph.lean) counts each loop twice. [FirstScale.prepare](lean/SuperlinearMcsp/FirstScale.lean) uses $d_0=2^{16}B_0$, allowing extra empty slots. The numerical estimate is

$$
4 C_* =4 d_0^{\beta-1}(1+2K_0)\le 2^{128} B_0^2.
$$

### Repetition count

Take $r=M(128+2q)$ grouping steps. Bernoulli gives $(1+1/M)^M\ge2$, hence $\rho^M\le1/2$ and $C_*\rho^r\le1/4$. For $g=\log d_0\le128+q$ the recurrence $d_{i+1}=8d_i^4$ gives

$$
\log d_r+1=4^r(g+1)\le 2^{2r+g}\le 2^\ell\le H_0 .
$$

Indeed $2r+g\le 2^{48}+\ell/2+128+\ell/2^{43}\le\ell$. In particular $d_r\le D$. Moreover $\prod_{i<r}8d_i^3=d_r/d_0$, so $b_0=\log D+\log(d_r/d_0)\le3H_0$. These implications are [Trigger.sufficient, telescoping and copy_bits](lean/SuperlinearMcsp/Trigger.lean).

## 4. Bounding growth per round

For a conditional numerical exponent it matters which constants occur to the power $s$. The following is one deliberately loose implementation of the bookkeeping in [§13.3](superlinear-mcsp.pdf#page=24). The length $H_0$ and its test have already been fixed. We may spend an arbitrary fixed amount on any one lookup rule. We keep those fixed costs outside repeated products.

* In a grouping step of degree $d\ge8$, the number of old positions in a group is $8d^3\le d^4$. Before placement a group has $d$ labeled neighboring groups. For the new slots all candidate sources can be reached within three old edges, so at most $(1+d)^3$ home groups enter. For each such group one can list all $8d^3$ positions and all $d$ ports. Each port has at most $8d^2$ choices of color shift, two placements and two types of term. It suffices to keep the separate local alternatives for each pair, since a global shift and placement are fixed by the layout. There is no enumeration of the subsets of pairs choosing one term. The assignment of block letters is summed privately or read from the transmitted bits. With indices into these lists, fewer than $d^{32}$ references or scalar records per output position suffice. The number of choices of the common shift and placement is at most $16d^2$.
* If the old maximum width is $m$, each new slot has width at most $2m_*m=4d^2m$ before any rounding to a balanced split, and at most $4d^2m+1$ after it. The private strings needed by new cuts and by comparisons are bounded by a fixed constant times the total number of incident old and new bits plus the number of slots. One may use $d^{32}(m+1)$ for the new data and at most $d^{32}$ copies of an old local description. No internal workspace of the table builder is charged to the online program.
* In the restoration step, one needs the $D^2$ demands of the current group, the incident ends for bundling and the corresponding groups at the opposite ends. There are at most $D$ such groups after splitting. Enumerating all positions and ports there costs at most $(D+1)D^2$ references. The demand matrix determines a unique allocation by the score and lexicographic tie rule in §12.3. The common table can reconstruct it offline when generating each answer. No route list is part of the online data.
* If every demand is at most $m$, each balancing edge carries at most the total demand $D^2m$, since its paths are simple. A uniform leg pads the pair demands to their maximum, at most $D^2m$, and hence uses at most $D^3m$ per edge. This crude width bound applies to every integer allocation, including the selected minimizer. Each shift test network has at most $512B_0$ vertices per position before simultaneous repetition. Thus $D^{32}(m+1)$ bounds the new bits per position, and $D^{32}$ bounds the number of source records. The path order fixes the local equalities and all padding.

Since $\prod_{i<r}d_i\le\prod_{i<r}8d_i^3\le D$, multiplying the step bounds and the restoration bound gives $D^{64}$ per round separately for the branching of source lists, the layout count, the multiplicative growth of width plus private bits, and the number of original bundles. Additive constants in a recurrence $x_{i+1}\le D^{64}x_i+K_D$ contribute at most $K_D D^{64s}$ after $s$ rounds. Including all stages of a tree costs at most another factor $2^s$. Widths and local ordinals use $O_D(s+\log(W+2))$ bits, masks use $O(\log Q)$ bits and the fixed instruction and local rule labels have length $O_D(1)$. In particular a record, a list of ancestors and the total rule data at a position can each be bounded by $O_D(D^{256s}\operatorname{polylog} H)$.

Each branch guesses one binary choice tape. For every candidate layout sequence the program evaluates the required comparisons of sums. A false sequence fails at its first disagreement with the tie rules. For the surviving sequence all final fields are functions of translated choice columns, local tags and masks. Absolute addresses remain in the plan. [Column.packed](lean/SuperlinearMcsp/ColumnOutput.lean) constructs these lists, including the relative locations of the external bits. For the implementation in Lean, [Column.sources_poly and sources_limit](lean/SuperlinearMcsp/ColumnLimits.lean) bound the common list and tag budget $r_H$ by
$$
r_H\le K_D(D^{128})^s(\lfloor\log H\rfloor+1),\qquad r_H^{64}\le U
$$
for all sufficiently large $H$. Here $128\cdot64<65536$, so $C=D^{65536}$ covers these products with fixed overheads and logarithms outside the exponential. [VM.Columns.copy_budget](lean/SuperlinearMcsp/VMGroupTime.lean) gives $Q(q+\log Q)\le 2P/J$. Even a full directory scan per external bit fits in the cost of the group pass. The leaf pass reuses the cache.

Since $\log D\le2H_0$, take

$$
A=2^{24}H_0,\qquad \alpha=1/A,\qquad \eta=1/(4A).
$$

We have $b_0\le3H_0$ and $32\log C\le2^{22}H_0\le A$. [Trigger.alpha_of_scale](lean/SuperlinearMcsp/Trigger.lean) proves that for all large $\nu=\lfloor\log H\rfloor$ and $s=\lfloor\nu/A\rfloor$ we have $10b_0s\le\nu$ and every fixed multiple of $C^s(\nu+1)^k$ is at most $2^{\lfloor\nu/16\rfloor}$. In fact $s=\lfloor(\log H)/A\rfloor$. The [timeout estimate](lean/SuperlinearMcsp/Timeout.lean) then applies under the stated packing and size hypotheses.

## 5. What can be computed without knowing the first length?

If there is an admissible test, fix one. By §1 with $\sigma=1/(8A)$, a sparse test of cost $S+kw\le kh^{1+\sigma}$ would give a routing test of cost $O(LH^{1+\sigma})$. This is $o(LH^{1+\eta})$, so the fixed overheads of the program simulation fit into its gate cap for all sufficiently large $H$. Sections 8–13 now use just the fixed test at $H_0$ and this one later test at $H$. They give the diagonal contradiction. Equivalently, one can use the dyadic bound of §1 with the constant multiplying the construction increased to include the costs of network compilation. This proves the claimed conditional exponent $1/(2^{27}H_0)$.

If there is no admissible test, every sufficiently large routing cost exceeds $LH\,2^{\lfloor(\log H)/2^{43}\rfloor}$. Taking $A=2^{41}$ in §1 gives exponent $2^{-44}$ for sparse relations. The transfer to MCSP at a fixed $c$ keeps the exponent.

For the explicit verifier, put $R=C'(\lfloor\log H\rfloor+1)^k$ with fixed $C',k$ and $B'=LH\,2^{\lfloor(\log H)/(4A)\rfloor}$. [Reserve.transfer](lean/SuperlinearMcsp/Reserve.lean) asks for the later routing test at cost $t'\le\lfloor B'/1024\rfloor$. It increases the length cutoff by using $1024$ times the circuit coefficient. Each of three stages has 65 calls per block. [VerifierSize.bound](lean/SuperlinearMcsp/VerifierSize.lean) bounds the network size per block by $32768\,LRH+780t'$ when the state and instruction circuit meet the stated $RH$ bounds. [VerifierSize.fits](lean/SuperlinearMcsp/VerifierScale.lean) puts this below $m_0=2B'$ for all sufficiently large $H$. This dyadic choice of $m_0$ is also used in [LaterScale.storage](lean/SuperlinearMcsp/LaterScale.lean) and [LayoutFit.timed](lean/SuperlinearMcsp/LayoutFit.lean).

The two alternatives give a sequence of bounded computations with at most one change of answer. [Router.decide_exact](lean/SuperlinearMcsp/Router.lean) checks the finite search criterion. [Selection.one_change and Selection.stabilizes](lean/SuperlinearMcsp/Selection.lean) prove the change bound and the dichotomy. At stage $j$ search for an admissible length up to $j$. Until one is found return $2^{-44}$. Thereafter use $1/(2^{27}H_0)$ for the least success. Since $\lfloor\log H_0\rfloor\ge2^{50}$, this value is strictly smaller than $2^{-44}$. [Selection.first_decrease and Selection.monotone](lean/SuperlinearMcsp/Selection.lean) show that the denominator can only increase. This computable sequence is eventually constant at a positive rational. It supplies neither a stopping criterion certifying that no change will occur nor a numerical lower bound on its limit independent of $H_0$. An unbounded search for the first admissible test need never terminate. The positive exponent of the original theorem therefore remains non-numerical.

[MatchingBatch.one_length](lean/SuperlinearMcsp/MatchingTransfer.lean) proves the forward implication with the actual circuit and its private inputs. [Reserve.transfer](lean/SuperlinearMcsp/Reserve.lean) also allows the routing budget to be divided by 1024 by increasing the cutoff from $C_t$ to $1024C_t$ in the dyadic estimate. The power is unchanged. The same file proves the first alternative and carries the second to both MCSP bounds under the exclusion of cheap later tests. [WordBlock.diagonal](lean/SuperlinearMcsp/BlockDiagonal.lean) proves the exclusion using the bounded evaluator constructed in [Main.evaluator](lean/SuperlinearMcsp/Main.lean). See the [program and its time budget](lean/README.md#the-bounded-evaluator).

The obstruction is specific to the current proof. It gives no impossibility statement about other ways of bounding the exponent. The explicit estimates above are for parity routing. The variable-field extension uses a topology fixed at the earlier length and recomputed scalar values, as explained in [the Lean guide](lean/README.md) and Appendix B of the manuscript.
