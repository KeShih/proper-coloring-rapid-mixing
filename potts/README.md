# Antiferromagnetic Potts models and Glauber-type dynamics for colorings

This package proves the theorems below in Lean 4.33.1. All of them use only the axioms `propext`, `Classical.choice` and `Quot.sound`. This is checked by `#print axioms` and by a kernel replay of the full dependency closure.

Throughout, $G$ is a finite simple graph with $n$ vertices, $m$ edges and maximum degree $\Delta$. In the antiferromagnetic Potts model, a monochromatic edge $e$ has weight $B_e\in[0,1]$ and every other edge has weight $1$.

## Theorems

### 1. Critical heat-bath mixing for List Potts models at positive temperature

[`Potts.list_potts_mixing`](Potts/Mixing/HeatBath.lean). Assume that:

- $G$ has $n\ge1$ vertices;
- the lists $L(v)\subseteq\{0,\dots,q-1\}$ are nonempty;
- every edge factor satisfies $b\le B_e\le 1$ for some $b>0$;
- at every vertex,
$$|L(v)|\ \ge\ \sum_{e\ni v}(1-B_e),$$
where equality is allowed.

The single-site heat bath picks a uniformly random vertex and resamples its label from the conditional Potts law on $L(v)$. Let $\varepsilon>0$ and $q\ge2$. For every start $x_0$ with $x_0(v)\in L(v)$ for all $v$, it satisfies $d_{\mathrm{TV}}(P^t(x_0,\cdot),\mu)\le\varepsilon$ once
$$t\ \ge\ \Big\lceil nD\Big(\tfrac{m\log(1/b)+n\log q}{2}+\log\tfrac1\varepsilon\Big)\Big\rceil,
\qquad D=\exp\!\Big(K\big(1+\log_+\tfrac{m(1-b)}{4(q-1)}\big)\Big),\quad K=\frac{4(q-1)}{b}.$$
Moreover $D\le e^K(m+1)^K$ for $b\le1$ (`Potts.Loc.critD_le`). So for fixed $q$ and $b$ the bound is polynomial in $n$, with degree $O(q/b)$. The bound is not uniform as $b\to0$, and $b=0$ is excluded. For $q=1$ every list is a singleton and the state space is a single point; the Lean statement covers this case with $D=1$.

[`Potts.critical_potts_mixing`](Potts/Mixing/Critical.lean) is the homogeneous case: $q$ colors, a common factor $0<B\le1$, and $(1-B)\deg v\le q$. This includes the critical equality $q=(1-B)\Delta$.

### 2. Wang–Swendsen–Kotecký dynamics for proper colorings

[`Potts.WSK.wsk_mixing`](Potts/WSK/Main.lean). Let $q\ge\Delta+1$ and $q\ge2$. The WSK chain on proper $q$-colorings does the following at each step:

- choose an unordered pair of distinct colors uniformly at random;
- flip every connected component of the two-colored subgraph by independent fair coins, including cyclic components.

Without any added laziness, the chain is reversible and positive semidefinite, with
$$\mathrm{gap}\ \ge\ \gamma=\frac{q-\Delta}{q(q-1)},\qquad d_{\mathrm{TV}}(t)\ \le\ \tfrac12\sqrt{|\Omega|-1}\;e^{-\gamma t}$$
from every start. For $0<\varepsilon<1$, the least $\varepsilon$-mixing time is at most $\max\big(0,\big\lceil\frac{q(q-1)}{q-\Delta}\big(\frac{n\log q}{2}+\log\frac{1}{2\varepsilon}\big)\big\rceil\big)$, the natural-number ceiling used in Lean.

### 3. Jerrum's original rule and the Metropolis chain

[`Potts.Jerrum.jerrum_polynomial_mixing`](Potts/Jerrum/HardMixing.lean). Take $k\ge\Delta+2$. Jerrum's chain on proper $k$-colorings picks a uniform vertex and a uniform color among all $k$, and recolors if the result is proper.

- Without any added laziness, the chain is reversible and positive semidefinite.
- On each fiber its local kernel is exactly $(1-a_v/k)I+(a_v/k)P_{H,v}$ with $a_v\ge k-\Delta$. So its gap is at least $\frac{k-\Delta}{k}$ times the heat-bath gap.
- Combined with the endpoint theorem `Endpoint.theoremA`, this gives polynomial worst-start mixing.

[`Potts.Jerrum.potts_metropolis_critical`](Potts/Jerrum/Critical.lean). Under the hypotheses of Theorem 1 with lists $\{0,\dots,k-1\}$, Jerrum's Metropolis chain at positive temperature is positive semidefinite. Its gap is at least $1/(k\,n\,D)$, and it satisfies the matching worst-start total-variation bound.

### 4. List colorings with $|L(v)|\ge\deg v$: exact zero test and counting

[`Potts.Rotor.rotorTest_iff_nonempty`](Potts/Rotor/Bridge.lean). For explicit lists with $|L(v)|\ge\deg v$, the reversible hole rotor decides exactly whether a proper list coloring exists. It is an explicit procedure: a greedy coloring, then at most $2n+1$ listed walks per root, each with at most $n^2+2n+1$ vertices.

On colorable instances, let $N_k$ be the number of partial colorings with $k$ blanks. Then $N_{k+1}\le 100(n+1)^6N_k$ ([`Potts.Rotor.rotor_proliferation`](Potts/Rotor/Bridge.lean)).

With the published package [`../zero-spare`](../zero-spare/), [`Potts.Backfill.degree_list_count`](Potts/Backfill/DegreeList.lean) gives **an FPRAS with exact zero detection for the number of proper list colorings, for all explicit lists with $|L(v)|\ge\deg v$**. This removes the proliferation hypothesis of `NoSpare.Estimate.list_count`.

### 5. FPRAS for heterogeneous List Potts models

[`Potts.Final.list_potts_fpras_names`](Potts/Counting/FinalRelabel.lean). The input is:

- a finite simple graph $G$;
- explicit lists $L(v)$ of natural numbers;
- rational edge factors $0\le B_e\le1$, where hard edges $B_e=0$ are allowed, such that at every vertex
$$|L(v)|\ \ge\ \sum_{e\ni v}(1-B_e)$$
(equality allowed);
- rationals $0<\varepsilon<1$ and $0<\delta<1$.

Let $Z=\sum_{x}\prod_{e\ \text{monochromatic in}\ x}B_e$, summed over all $x$ with $x(v)\in L(v)$ for every $v$ (in Lean, the lists are `A` and the factors `β`). The algorithm `finalAlgNames` reads a tape of fair bits and satisfies:

1. **Exact zero test.** The rotor test on the graph of zero-weight edges succeeds if and only if $Z>0$.
2. **Sign.** If $Z=0$, the output is $0$ on every tape. If $Z>0$, the output is positive on every tape.
3. **Accuracy.** $|\widehat Z-Z|\le\varepsilon Z$ with probability at least $1-\delta$.
4. **Random bits.** The tape has at most $2^{256}N^{80}\varepsilon^{-32}(\log(1/\delta)+1)$ bits, where $N=n+m+|\bigcup_vL(v)|+2$. The bound does not depend on the bit size of the rationals or of the names.

[`Potts.Final.list_potts_fpras`](Potts/Counting/Final.lean) is the same statement for lists inside $\{0,\dots,p-1\}$, with $p$ in place of $|\bigcup_vL(v)|$.

Lean proves (1)–(4) for the algorithm defined in Lean. That definition orders the sites, the edges and the tape blocks by a choice (`Fintype.equivFin`); an implementation fixes any order. That its running time is polynomial in the input bit length is argued from the definitions; it is not formalized.

### 6. Hardness below the threshold

Fix integers $q\ge3$ and $\Delta\ge3$ and a real $0\le B<1$ with
$$q\ <\ (1-B)\,\Delta.$$
For $B=0$ (proper colorings) this is $q<\Delta$. Fix also a degree bound $d_0$ and reals $a<b$ for the MaxCut gap. A MaxCut input is a graph $D$ with maximum degree at most $d_0$, no isolated vertices and $m\ge1$ edges; it is a YES instance if $\mathrm{maxcut}(D)\ge bm$ and a NO instance if $\mathrm{maxcut}(D)\le am$.

[`Potts.Hardness.gapMaxCut_to_pottsThreshold_below`](Potts/Hardness/Unconditional.lean) (approximate counting). There are a fixed construction $D\mapsto H(D)$, a constant $C$, a real $\eta>0$ and rationals $U,V>0$ such that, for every MaxCut input $D$:

- $H(D)$ is a simple, triangle-free, $\Delta$-regular graph with $n\le Cm$ vertices;
- let $Z=Z_{H(D)}(q,B)$, and let $\widehat Z$ be any number with $e^{-\eta n}Z\le\widehat Z\le e^{\eta n}Z$. If $D$ is a YES instance, then $\widehat Z>U^NV^m$. If $D$ is a NO instance, then $\widehat Z\le U^NV^m$.

Here $N=2|V(D)|+z'm$, where the constant $z'$ is part of the construction; the threshold keeps the graph-dependent baseline. [`Potts.Hardness.maxCut_gap_reduction_below`](Potts/Hardness/Unconditional.lean) is the same statement with the vertex count of $H(D)$ made explicit.

[`Potts.Hardness.gapMaxCut_to_sampler_below`](Potts/Hardness/Unconditional.lean) (sampling). Under the same hypotheses there are a construction $D\mapsto H(D)$ of the same kind, with its own parameters, and a fixed randomized local decoder. It reads a coloring of $H(D)$ and outputs a cut of $D$. The graphs $H(D)$ are simple, triangle-free and $\Delta$-regular with $O(m)$ vertices, and they are properly 3-colorable (`ReductionData.graph_colorable_three`).

- If $D$ is a YES instance, then for every law within total variation $1/4$ of the Gibbs law on $H(D)$, a sample decodes to a cut with more than $cm$ edges with probability at least $5/8$. Here $a<c<b$ is a fixed rational.
- If $D$ is a NO instance, no coloring decodes to such a cut.

Both reductions use the port estimate [`Potts.Hardness.Ports.portEstimateClaim`](Potts/Hardness/Ports/Main.lean). With a phase law fixed first, it gives, for every port bound $M$ and tolerance $\varepsilon>0$, a fixed bipartite $\Delta$-regular gadget with marked ports. For every number $j\le M$ of marked ports, its partition functions with prescribed port spins are within $e^{\pm\varepsilon}$ of the phase mixture. It is proved on the whole range above via random regular graphs, by first- and second-moment bounds, two-replica concentration and terminal-ratio estimates. The reductions themselves, with the premise `Potts.Hardness.PortEstimate` ([`Potts/Hardness/Defs.lean`](Potts/Hardness/Defs.lean)) as a hypothesis, are `Potts.Hardness.maxCut_gap_reduction`, `Potts.Hardness.gapMaxCut_to_pottsThreshold` and `Potts.Hardness.Samp.gapMaxCut_to_sampler_strong`.

Reading these reductions as NP-hardness of approximate counting, and the sampling result as "no such sampler unless $\mathrm{NP}=\mathrm{RP}$", uses two facts that the formal statements do not contain:

- NP-hardness of the bounded-degree MaxCut gap promise problem for suitable $d_0$, $a<b$. This is an external theorem, documented with sources in [`Potts/Hardness/Complexity.lean`](Potts/Hardness/Complexity.lean); it is not assumed as an axiom.
- Polynomial-time computability of the reduction: of $D\mapsto H(D)$, of the threshold $U^NV^m$ (which has $O(m)$ bits) and, for sampling, of the decoder (lookups in fixed finite tables and one cut evaluation). The size bounds are formal. The gadget is a fixed finite graph whose existence is proved. The formal map numbers the incidences at each logical vertex (each gadget copy) by a choice; an algorithm fixes any numbering.

### 7. The analytic core

These results are the analytic input to Theorem 1, to the Metropolis chain of Theorem 3 and, except for the edge projection, to Theorem 5. Theorem 2 uses only the signed forest curvature.

| Result | Lean declaration |
|---|---|
| Retained-current edge toggle: $2\sum_{x\in\Omega^+}(L^-f-L^+f)^2+C^+\le C^-$, with $C^\pm=J^\pm_u+J^\pm_v$ keeping both new endpoint charges | [`Potts.toggle`](Potts/Toggle/Main.lean) |
| Signed forest curvature on one hard instance: $\sum_i(\lvert L_i\rvert-\deg_H i)J_i\le2\lVert L_Hf\rVert^2$; the spare may be negative | [`Potts.fc`](Potts/Forest/FC.lean) |
| Averaged effective-spare curvature: $\sum_i(\sigma^{\mathrm{eff}}_i+\lambda_i)\,\mathbb E_\rho J_i\le2\lVert Lf\rVert_\mu^2$, with $\sigma^{\mathrm{eff}}_i=\lvert A(i)\rvert-\sum_{e\ni i}(1-B_e)$ | [`Potts.averaged_curvature`](Potts/Model/Averaged.lean) |
| Gap at arbitrary positive masses: if $\sigma^{\mathrm{eff}}_i+\lambda_i\ge a\,w_i$ at every movable site, then $a\langle f,Lf\rangle_\mu\le2\lVert Lf\rVert_\mu^2$ | [`Potts.averaged_gap`](Potts/Model/Gap.lean) |
| Edge projection: $\sum_{e\in E}\operatorname{Var}(\mathbb E[f\mid X_e])\le\frac{4(q-1)}{a}\operatorname{Var}f$ | [`Potts.edge_projection`](Potts/Mixing/EdgeProjection.lean) |

## Method

**Averaging over random hard instances.**

1. Each edge is made hard independently with probability $1-B_e$, and each site may receive a private blank.
2. The forest curvature inequality of [`../endpoint`](../endpoint/lean/) holds on every resulting hard list-coloring instance.
3. Averaging these instances with their unnormalized joint weight produces the Potts law.

**From curvature to a spectral gap.** The retained-current toggle shows that the variance of each edge flag is paid exactly by the spare that the edge frees. As a result, the averaged spare becomes the effective spare $\sigma^{\mathrm{eff}}$. Explicit masses turn this into a spectral gap; permanent pins are exempt.

**Critical mixing.** The proof localizes by finitely many rounds of edge inspection with linear heating of the monochromatic weights. It bounds the variance lost in each round by the edge projection estimate and passes to the limit in the number of rounds. No continuous-time process is used.

**Counting.** The FPRAS first runs the exact zero test. Call an edge *tiny* if its factor is below a threshold $\theta$ of order $\varepsilon/(m+n)$, and a site *tight* if its list size equals its number of tiny edges. Deleting the non-tiny edges at tight sites (setting their factors to $1$) gives a partition function $Z'$ with $(1-\varepsilon/128)Z'\le Z\le Z'$. Moreover $Z'$ is a product over the tiny components whose sites are all tight, each a degree-list instance, times a remainder. Each factor is estimated by blank-pin telescoping with a fair-bit sampler for the flag-averaged forest dynamics (random hard-edge and blank flags, then flips of small two-colored trees). Its spectral gap comes from `Potts.averaged_gap`, and its bound does not depend on the edge factors; the single-site heat bath of Theorem 1 is not used. A tight component that fails the rotor test is expanded by peeling one edge at a time, making the earlier edges hard; each peeled graph is colorable (`Potts.Rotor.colorable_deleteEdges`), so the rotor proliferation bound applies to its blank model.

**Hardness.** $H(D)$ places a copy of a fixed bipartite $\Delta$-regular graph $G_*$, with some marked edges removed, at each vertex of a logical multigraph built from $D$ (two logical vertices for each vertex of $D$ and $z'$ shared ones for each edge), and joins the freed ports along the logical edges. The port estimate, proved by the second-moment method on random regular graphs, controls the partition function of the gadget with prescribed port spins, within a factor $e^{\pm\varepsilon}$, by a mixture over finitely many phases. Below the threshold the phases are nonuniform, so the partition function of $H(D)$ records the size of the maximum cut of $D$.

**WSK and Jerrum's rule.** These follow from exact operator comparisons with the forest generator and with the heat bath.

The source documents, an effective-degree flag/forest proof and an independent correctness review, are not part of this repository. The docstrings cite sections of the review notes. The Lean statements are self-contained.

## Reproducing the checks

Keep the repository layout: this package requires `../spare-one` and `../zero-spare`, and through them `../endpoint/lean`.

```sh
cd potts
lake exe cache get
lake build Potts
lake env lean -j1 Check.lean
sh verify.sh
```

`verify.sh` builds the package and rewrites the axiom audit [`verification/axioms.txt`](verification/axioms.txt) and the kernel replay [`verification/replay.txt`](verification/replay.txt).

The replay reads every project module reachable from `Potts`. It re-checks every project declaration in the Lean kernel, including repeated theorem proofs under fresh names. It also traverses all dependencies to enforce the axiom policy. The recorded replay checks 22,991 declarations, including 16,911 theorems, in 961 project modules; the 201 Potts modules contribute 5,419 declarations, including 4,617 theorems.

Lean proves the mathematical statements above, including the explicit step counts and bounds. Machine running time (a cost model) is not formalized.
