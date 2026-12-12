# Approximate counting with one spare color

For a finite simple graph $G$ with $n$ vertices, $m$ edges and maximum degree $\Delta$, set $q=\Delta+1$. Write $Z$ for the number of proper colorings by the labeled colors $0,\ldots,q-1$. The estimator satisfies

$$\Pr\!\left[|\widehat Z-Z|\le\varepsilon Z\right]\ge 1-\delta
\qquad (0<\varepsilon,\delta<1).$$

The main [Lean theorem](SpareOne.lean) covers every nonempty vertex set, every edge order, every injective ranking of vertices and every proper initial coloring. [Greedy coloring](SpareOne/Nonempty.lean) supplies a start. An [edge order exists](SpareOne/EdgeProduct.lean), and the vertices can be numbered in input order. With no vertices, return one by [`SpareOne.empty_count`](SpareOne/EdgeProduct.lean). With no edges, the product is empty and the algorithm uses no random bits.

```lean
import SpareOne

#check SpareOne.delta_plus_one_fpras
#check SpareOne.tapeMedian_fair
#check SpareOne.sampler_mixing
#print axioms SpareOne.delta_plus_one_fpras
```

## How to reproduce the checks

Keep the repository layout intact. [Lake](lakefile.toml) imports the existing [endpoint package](../endpoint/lean/) by relative path. Both packages use Lean 4.33.1. From the repository root run

```sh
cd spare-one
lake exe cache get
lake build SpareOne
lake env lean -j1 Check.lean
lake env lean -j1 --run Replay.lean
```

[Check.lean](Check.lean) prints the [axioms of the key theorems](verification/axioms.txt). [Replay.lean](Replay.lean) loads external dependencies as its base environment, collects the project modules reachable from `SpareOne`, and replays their declarations in the official Lean kernel. It also checks repeated proof bodies under fresh names and follows dependencies to audit the axioms.

The [recorded run](verification/replay.txt) checked 5,138 declarations, including 3,231 theorems, across 220 project modules. The 35 modules in `SpareOne` contributed 223 theorems. Three compiler-generated runtime helpers were excluded from replay. The only axioms found were `propext`, `Classical.choice` and `Quot.sound`. This verification uses the Lean 4.33.1 kernel with the pinned external libraries. The separate Comparator and multi-checker reports for the Glauber dynamics proof cover that earlier result.

## Why the sampler works

The argument extends to explicit lists $L(v)\subseteq\{0,\ldots,q-1\}$ with $|L(v)|\ge \deg_G(v)+1$. Ordinary coloring takes the full palette at every vertex.

1. **Connectivity.** Delete a vertex $v$ and lift a sequence of tree flips on the remaining graph. If a color is available at $v$ on both sides of a flip, use that color. Otherwise the [conflict lemma](SpareOne/ConnConflict.lean) shows that exactly one changed vertex is adjacent to $v$. The flip then extends by attaching $v$ as a leaf. This gives [connectivity even with fixed boundary colors](SpareOne/ConnReach.lean).
2. **Spectral estimate.** The [weighted forest argument](SpareOne/Coercivity.lean) uses the [three-color inequality](../endpoint/lean/Endpoint/ForestTheorem.lean) from the earlier development. Each pinned neighbor removes at most one color, so each live site still has at least one spare color. Taking unit weights and using connectivity gives the [tree inequality and spectral gap](SpareOne/Mixing.lean).
3. **One proposal.** With probability $1/2$ hold the coloring. Otherwise choose a uniform vertex $v$ and a uniform color $c$. Find the connected component of $v$ induced by its current color and $c$. Swap these colors if they differ, the component is a tree, the new coloring respects the lists and $v$ has the least rank in the component. Otherwise hold. The [least-rank rule](SpareOne/KernelProposal.lean) gives each legal off-diagonal flip exactly one proposal. The lazy reversible kernel has gap at least $1/(2nq)$.

## From sampling to counting

Insert the edges in any order. Immediately before edge $i$ is added, let $p_i$ be the probability that its endpoints have different colors under the uniform coloring of the current graph. Conditional on the other vertices, one endpoint still has at least two available colors. At most one conflicts with the opposite endpoint. Hence $p_i\ge 1/2$, and [the count telescopes](SpareOne/EdgeProduct.lean) as

$$Z=\left(\prod_v |L(v)|\right)\prod_{i=1}^{m}p_i.$$

For $m>0$, estimate each factor by a fraction of successes in $N$ independent walks. Each walk starts from the same proper coloring of the full graph, which remains proper on every prefix. The [schedule](SpareOne/Schedule.lean) uses

$$t=\left\lceil 2nq(nq+32m/\varepsilon)\right\rceil,
\qquad N=\left\lceil 4096m^3/\varepsilon^2\right\rceil.$$

After $t$ steps the bias is at most $\varepsilon/(32m)$. The [second-moment bound](SpareOne/Concentration.lean) controls the sampling error by the same amount simultaneously for all edges with probability at least $3/4$. The resulting [product estimate](SpareOne/Counting.lean) has relative error at most $\varepsilon$. The [tape construction](SpareOne/TapeProduct.lean) proves the joint sampling law from disjoint blocks of uniform draws.

## Random bits and cost

Take the median of $2r+1$ independent estimates with $r=\lceil 4\ln(2/\delta)\rceil$. For ordinary coloring at $q=\Delta+1$, [the proposal bound](SpareOne/Cost.lean) is

$$T=(2r+1)mNt\le 274499\,(8\ln(2/\delta)+3)n^{12}\varepsilon^{-3}.$$

Each proposal uses a [uniform ticket](SpareOne/WalkStep.lean) with $D=2nq$ possible values. For $T>0$, draw $T$ independent blocks of $B=\lceil\log_2\lceil 2TD/\delta\rceil\rceil$ fair bits each. Interpret a block as an integer $u$ in $[0,2^B)$. If $u\ge D\lfloor 2^B/D\rfloor$, terminate and return zero. Otherwise use $u\bmod D$. The [rejection bound](SpareOne/Tickets.lean) is $TD/2^B\le\delta/2$. The [median bound](SpareOne/TapeMedian.lean) allocates the other $\delta/2$ to estimation error. The success probability includes the requirement that **every** block be accepted.

### Scope of the complexity claim

Lean proves the finite-tape probability bound and the number of proposals. The following implementation argument supplies the bit complexity. The Lean definitions are mathematical specifications and the repository does not certify a compiled executable or a machine-level running time.

For rational inputs one can use $r=4\lceil\log_2(2/\delta)\rceil$, computed by integer comparisons. This satisfies the lower bound in `tapeMedian_fair`. Recompute $T$ and $B$ with this $r$ and use `delta_plus_one_cost`, which gives the bound $274499(2r+1)n^{12}\varepsilon^{-3}$ for any $r$. All remaining ceilings use rational arithmetic or comparisons with powers of two. The tape has $TB$ bits.

A graph search finds the proposed component and checks the tree condition in polynomial time. Each ordinary batch estimate has the form $q^n\prod_i h_i/N^m$ with integer hit counts $0\le h_i\le N$. The numerator and denominator have polynomial bit length, and the median can be selected by exact comparisons. Thus the running time is polynomial in the input length, $1/\varepsilon$ and $\log(1/\delta)$. The large explicit upper bound is intended to establish polynomial growth.
