# Integer votes and real-weight margins for dense MCSP

[Corollary 7 in the paper](dense-mcsp.pdf) bounds the total weight of an exact integer vote. For real weights one can rescale every coefficient and the threshold together. The corresponding quantity is the separation between positive and negative scores divided by total absolute weight. The same distribution on positive tables controls both quantities.

## Integer weights

Write $D=2^n$ and $w=\lceil\log_2 n\rceil$. Consider a finite family of deterministic circuits over the full binary basis with

$$
\mathrm{MCSP}_{\lfloor D/n\rfloor}(x)
=\left[\sum_j a_j T_j(x)\ge t\right],
\qquad a_j,t\in\mathbb Z,\qquad \lVert a\rVert_1=\sum_j |a_j|.
$$

The threshold gate is free. The tests may share gates. Each test's size counts the gates needed for its output.

| Size of every test | Required total absolute weight | Range |
| --- | --- | --- |
| $(3-\varepsilon)D$ or less | $\lVert a\rVert_1\ge 2^{\Omega_\varepsilon(D/n)}$ | Fixed $0<\varepsilon\le3$, sufficiently large $n$ |
| $(3-11w/n)D$ or less | $\lVert a\rVert_1>2^{D/(2^{40}n^{24})}$ | $n\ge 2^{128}$ |

For majority, $\lVert a\rVert_1$ counts votes with repetitions. If every weight has magnitude at most $A>0$, then at least $\lVert a\rVert_1/A$ tests are needed. Arbitrary integer weights leave the number of distinct tests undetermined.

### Sampling one test

The reduction in §2.2 uses the integer gap as in [Hampton and Khan, Lemma 4.1](https://hexagonmath.org/pdf/2612.10709v1#page=15). Complement every test with a negative coefficient, replace its weight by its absolute value and put $r=t+\sum_{a_j<0}|a_j|$. The new score $V$ lies in $[0,\lVert a\rVert_1]$ and satisfies $V-r=\sum_j a_jT_j(x)-t$. Clip $r$ to $r'=\min(\lVert a\rVert_1+1,\max(0,r))$. Positive inputs have $V\ge r'$ and negative inputs have $V+1\le r'$.

Independently of the input, draw one output with probability proportional to the indicated weight.

| Output | Weight |
| --- | ---: |
| Test $j$, complemented if needed | $\lvert a_j\rvert$ |
| Constant one | $\lVert a\rVert_1+1-r'$ |
| Constant zero | $r'$ |

The weights sum to $2\lVert a\rVert_1+1$. The accepting weight $\lVert a\rVert_1+1-r'+V$ is at least $\lVert a\rVert_1+1$ on positives and at most $\lVert a\rVert_1$ on negatives. Success on each input is at least $1/2+1/(2(2\lVert a\rVert_1+1))$. Each draw costs at most one extra gate to complement an output.

If advantage $\alpha/2$ forces a draw larger than $b\ge0$ and all tests have size at most $b-1$, then $2\lVert a\rVert_1+1>1/\alpha$. Otherwise the sampler achieves the required advantage within budget. For fixed $\varepsilon$ use Corollary 6 with $\sigma=1$ and a fixed integer $u\ge40$ such that $73\cdot2^{-u}<\varepsilon/2$. This gives $\log_2(1/\alpha)=D/(2^{23u+16}n)$ and eventually $b\ge(3-\varepsilon)D+1$.

For the explicit bound take $u=w$, $v=\lceil\log_2 w\rceil$ and the budget from the proof of Theorem 1 before rounding,

$$
b=\left(3-\frac{9w+9v+145}{n}\right)D,\qquad
b-(3-11w/n)D=(2w-9v-145)D/n\ge1.
$$

Here $v\le w/16$ for $w\ge128$. Since $2^w<2n$ and $41+24w\le n$,

$$
\log_2(2\lVert a\rVert_1+1)>\log_2(1/\alpha)=\frac{D}{2^{23w+16}n}
\ge\frac{2D}{2^{40}n^{24}}\ge\frac{D}{2^{40}n^{24}}+2.
$$

This implies $\lVert a\rVert_1>2^{D/(2^{40}n^{24})}$.

## Real weights

For $n\ge2^{128}$, an integer $40\le u\le w$ and $0<\sigma\le1$, use the full statement of Theorem 3 in §5. Put

$$
Y=\{x:\mathrm{MCSP}_{\lfloor\sigma D/n\rfloor}(x)=1\},\quad
\rho=\sigma-\frac{3w+5}{n}-8\cdot2^{-u}>0,\quad
\alpha=2^{-D/(2^{23u+16}n)}.
$$

Let $U$ be uniform on all tables, $\nu$ the common distribution on $Y$, and $\nu_0=U(\,\cdot\mid x\notin Y)$. For any integer $1\le h\le\rho D$ and any finite family of tests of size at most $g$, set

$$
\eta=\exp\left(-\frac{\max(9h-6D-g,0)^2}{18h}\right),\qquad F(x)=\sum_j a_j T_j(x),\qquad a_j\in\mathbb R.
$$

Then the margin satisfies

$$
\boxed{\min_{x\in Y}F(x)-\max_{x\notin Y}F(x)
 \le (\alpha+\eta+\alpha^2)\sum_j |a_j|.}
$$

For either output bit $b$, the leaves at depth at most $h$ of the exact affine tree for $T_j$ give $\Pr_\nu[T_j=b]\ge(1-\alpha)(\Pr_U[T_j=b]-\eta)$. Using both bits yields $|\mathbb E_\nu T_j-\mathbb E_U T_j|\le\alpha+\eta$. Conditioning $U$ on negative tables changes the expectation by at most $U(Y)\le\alpha^2$. The same pair of distributions works for every test. Multiply the resulting bounds by $|a_j|$, sum, and use

$$
\min_{x\in Y}F(x)-\max_{x\notin Y}F(x)\le\mathbb E_\nu F-\mathbb E_{\nu_0} F.
$$

At $\sigma=1$ and $u=w$, §5.5 permits $h\le\rho_*D$ with $\rho_*=1-(w+v+16)/n$ and the same $\alpha$. For $h=\lfloor\rho_*D\rfloor$ and $g=(3-11w/n)D$ the proof of Theorem 1 gives $\eta<\alpha^2$. An exact integer vote has margin at least one, so this also recovers the explicit weight bound.

## Verification

[Vote.lean](lean/DenseMcsp/Vote.lean) proves `Vote.sampler`. [VoteResults.lean](lean/DenseMcsp/VoteResults.lean) proves `Vote.vote_fixed` and `Vote.vote_three_wide` with the tree and distribution proofs supplied. [Margin.lean](lean/DenseMcsp/Margin.lean) proves `tree_bias`, the general inequality `Vote.margin` and its specialization `Vote.margin_mcsp` for $h\le\rho D$. The extension to $\rho_*$ uses the general inequality with [`wideLaw`](lean/DenseMcsp/CommonLawWide.lean). See the [Lean guide](lean/README.md#build) for verification commands.

[check_vote.py](checks/check_vote.py) checks the Element Distinctness example in §1.2, the sampling identities for up to four tests with weights from $-2$ to $2$ and the numerical inequalities around powers of two. From this directory run `python3 -B checks/check_vote.py`.
