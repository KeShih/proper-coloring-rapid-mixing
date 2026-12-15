# From the announcement to the Lean statements

[Paper](../paper/v3.pdf) · [Statement index](README.md#theorems-a-f) · [Audit proofs](Claims.lean) · [Reproduction](REPRODUCE.md)

The comparison covers the statements of Theorems A–F in the [thirteen-page announcement](../paper/v3.pdf). The translation from prose to formulas is a human judgment. Lean checks the formulas and proofs. Comparator checks that two Lean statements agree and examines the definitions they depend on. Neither process establishes novelty or evaluates the exposition.

## Two single-site chains

A finite simple graph is represented by a finite type with decidable equality and a decidable adjacency relation. The palette is numbered from $0$ to $q-1$. Mixing assumes a nonempty vertex set. The audit [defines both transition matrices and their powers](Claims.lean#L24-L49) by finite sums.

* **Heat bath.** Choose a vertex uniformly and draw its new color uniformly from all feasible colors, including the current color.
* **Jerrum’s chain.** Choose a uniform vertex and a uniform color from the entire palette. Reject an improper update.

For each chain the success condition quantifies over **every proper start** at one common integer time and compares its distribution with the uniform law in total variation. The two chains may reach the desired error at different times. An integer time below the stated real bound implies the same bound for the least mixing time.

**A, page 1.** In [PaperClaims.A](Claims.lean#L79-L90) the two absolute constants come before the graph, $q$ and $\delta$. Both chains are covered at $q\ge\Delta+2$ and $0<\delta\le 1/2$. The exponent may be a positive integer.

**B, page 1.** [PaperClaims.B](Claims.lean#L92-L103) retains $q\ge\Delta+2$ and also requires $q\ge(1+\varepsilon)\Delta$. The constant in the $n\log(n/\delta)$ bound can depend on $\varepsilon>0$ alone. This distinction matters on a clique. At $q=\Delta+2$ a proposal to change a specified vertex succeeds with probability $1/(nq)$ per step.

**E, page 9.** [PaperClaims.E](Claims.lean#L105-L139) uses exactly B’s two palette assumptions. It applies to every observable nonnegative on the proper colorings. The resampling mean identifies the contribution of each site with the expected conditional entropy. The tensorization constant depends only on $\varepsilon$.

## A different chain at one spare color

**D, page 3.** Each list lies in the palette and has at least $\deg(v)+1$ colors. [TreeClaims.D](Claims.lean#L200) gives positive-probability connectivity, a symmetric stochastic matrix, a spectral gap of at least $1/(2nq)$ and an explicit total variation bound.

[The transition matrix](Claims.lean#L162-L190) assigns mass $1/(2nq)$ to each legal exchange on a tree. Properness of the result forces the exchanged set to include the full two-color component. The [proposal identity](../spare-one/SpareOne/KernelProposal.lean#L125) realizes this rule using a fair holding coin and a uniform vertex and color. A fixed injective ranking gives each allowed component exactly one proposing vertex. The four-cycle in the [illustration](../paper/tree-flip.png) fails the tree condition even though exchanging the two colors would preserve properness.

## Counting at and above the degree

**C, pages 1 and 6.** The original [ordinary counting theorem](../zero-spare/NoSpare/Ordinary.lean#L305) treats small palettes, the clique obstruction, the large-palette estimate and the remaining sampling regime. The [fair-tape argument](../zero-spare/NoSpare/Tape.lean) accounts for discretization loss. The [cost bound](../zero-spare/NoSpare/Cost.lean) counts proposals.

[CountClaims.C](Claims.lean#L361-L446) supplies an additional derivation of the probability and random-bit guarantees, including the empty graph. It specializes the list Potts estimator to full lists with every edge factor zero. Each assignment then contributes exactly its proper-coloring indicator. This route uses the Potts estimator in place of the dedicated small-palette procedure.

For rational relative error $0<\eta<1$ and failure probability $0<\delta<1$, if $2m<\eta q$, return $q^n$ with no random bits. Otherwise $q\le 2m/\eta$, so constructing the full lists takes only polynomially many entries even when $q$ is given in binary. Combining the branches gives the [bit bound](Claims.lean#L335)

$$
2^{256}(n+m+2m/\eta+2)^{80}\eta^{-32}(\log(1/\delta)+1).
$$

The [success predicate](Claims.lean#L329-L333) requires zero on every tape if the count is zero, a positive output on every tape if the count is positive, and relative error at most $\eta$ on at least a $1-\delta$ fraction of the fair tapes.

## List Potts models

The local condition in both parts of F is

$$
|L(v)| \ge \sum_{e\ni v}(1-B_e)
$$

at every vertex, with equality allowed. A monochromatic edge contributes $B_e$ and any other edge contributes one.

**F(i), page 10.** [CountClaims.F_count](Claims.lean#L341-L357) uses explicit finite lists, rational $B_e\in[0,1]$ and the [published estimator](../potts/Potts/Counting/FinalRelabel.lean#L197). It covers zero edge factors. The success predicate is the same as for C, with the partition function in place of the number of colorings. The random-bit bound depends on the size of the union of the lists.

**F(ii), page 10.** [PottsClaims.F_mix](Claims.lean#L250-L289) requires nonempty lists contained in a common palette and real factors $b\le B_e\le1$ with $b>0$. It uses the single-site heat bath and the normalized Gibbs weights on the full product of the lists. The bound is polynomial in graph size for **fixed $q$ and $b$**. Its exponent can depend on both. Taking $\min(b,1)$ also covers a graph without edges.

## What the complexity statements require

For C and F(i), the formal estimators are functions with real-valued outputs. Random-bit bounds alone cannot establish a polynomial running time. Section 8 of the paper describes the extra argument about graph operations, computing the estimators and bit lengths in exact arithmetic. Full implementation costs remain outside Lean.

The [reductions in Section 7](../potts/Potts/Hardness/Unconditional.lean) apply strictly below the threshold. Their interpretation as hardness results uses the external bounded-degree MaxCut gap theorem and polynomial-time computation of the reduction maps. The checks include the mathematical reductions.

## What the challenge tests

The [question template](inputs/Unified.lean.in) uses explicit formulas for all seven statements. It imports Mathlib and `Potts.Counting.FinalRelabel` to identify the concrete estimator in the two counting statements. The formulas and the [audit proofs](Claims.lean) were prepared together. They are available side by side for review.

Only the questions have proof placeholders. The audit proof module imports neither the questions nor the negative control. The control lowers A’s hypothesis to $q\ge\Delta+1$ while leaving the submitted solution unchanged. Its expected failure demonstrates that the comparison detects this specific discrepancy.
