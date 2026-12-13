# Antiferromagnetic Potts models and Glauber-type dynamics for colorings

This package proves the theorems below in Lean 4.33.1. Every result is unconditional unless it is marked **conditional**. All of them use only the axioms `propext`, `Classical.choice` and `Quot.sound`. This is checked by `#print axioms` and by a kernel replay of the full dependency closure.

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

### 5. Hardness below the threshold (conditional)

The following theorems are **conditional** on a port premise. They hold for fixed integers $q,\Delta\ge3$ and $0\le B<1$.

The premise is `Potts.Hardness.PortEstimate q Δ B`, stated in [`Potts/Hardness/Defs.lean`](Potts/Hardness/Defs.lean). It is an estimate for the partition functions of random regular gadgets with marked ports. It is a hypothesis of these theorems and is not proved in this release. Its intended instantiation is the below-threshold regime $q<(1-B)\Delta$, where the gadgets have nonuniform phases; the theorems below are therefore conditional reductions, not unconditional threshold theorems.

- [`Potts.Hardness.maxCut_gap_reduction`](Potts/Hardness/Reduction.lean) is a gap-preserving reduction.
  - It reduces the bounded-degree MaxCut gap promise problem to approximating the Potts partition function within $e^{\eta n}$.
  - The target graphs are simple, triangle-free and $\Delta$-regular, with $O(m)$ vertices.
  - The answer is read off the rational threshold $\widehat Z>U^NV^m$, which keeps the graph-dependent baseline.

  [`gapMaxCut_to_pottsThreshold`](Potts/Hardness/Complexity.lean) states the reduction as a map between promise problems.
- [`Potts.Hardness.Samp.gapMaxCut_to_sampler_strong`](Potts/HardSamp/Decoder.lean) works on the same instances, which are properly 3-colorable (`ReductionData.graph_colorable_three`).
  - For every sample law within total variation $1/4$ of the Gibbs law, a fixed decoder accepts YES instances with probability at least $5/8$.
  - It never accepts NO instances, for any sample law.

Reading these reductions as NP-hardness, and the sampling result as $\mathrm{NP}=\mathrm{RP}$, needs two further facts that the formal statements do not contain:

- NP-hardness of the bounded-degree MaxCut gap promise problem. This is an external theorem; it is documented, not assumed as an axiom.
- Polynomial-time computability of the reductions. Their size bounds are formal.

### 6. The analytic core

These results are the common input to Theorems 1–4.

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

The replay reads every project module reachable from `Potts`. It re-checks every project declaration in the Lean kernel, including repeated theorem proofs under fresh names. It also traverses all dependencies to enforce the axiom policy. The recorded replay checks 20,290 declarations, including 14,582 theorems, in 861 project modules; the 104 Potts modules contribute 2,745 declarations, including 2,310 theorems.

Lean proves the mathematical statements above, including the explicit step counts and bounds. Machine running time (a cost model) is not formalized.
