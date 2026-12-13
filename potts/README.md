# Antiferromagnetic Potts models (in progress)

This package is a Lean 4.33.1 formalization, in progress, of results on the antiferromagnetic (list) Potts model, where a monochromatic edge $e$ has weight $B_e\in[0,1]$ and every other edge has weight $1$. The targets are:

1. an FPRAS for the heterogeneous List Potts partition function when $|L(v)|\ge\sum_{e\ni v}(1-B_e)$ at every vertex, with exact zero detection;
2. polynomial worst-start mixing of the single-site heat bath at positive temperature under the same local condition (edge factors in $[b,1]$, $b>0$), including equality;
3. hardness of approximate counting and sampling below the threshold, conditional on explicitly stated premises.

This release contains **milestone M1**, the analytic core shared by targets 1 and 2. Every declaration below is proved without `sorry`; the axiom audit and a kernel replay of the full dependency closure find only `propext`, `Classical.choice` and `Quot.sound`. The other milestones are listed at the end and will be published as they are completed.

The development builds on the forest curvature inequality of [`../endpoint`](../endpoint/lean/) (through [`../spare-one`](../spare-one/)) and adds no axioms.

## Setting

Let $G$ be a finite simple graph with public lists $A(v)\subseteq\{0,\dots,p-1\}$, edge factors $\beta_e\in[0,1]$ and blank probabilities $\lambda_v\in[0,1]$; every vertex also has a private blank label. A *flag configuration* $F=(S,D)$ makes each edge $e$ hard with probability $1-\beta_e$ and enables the blank of $v$ with probability $\lambda_v$, independently. The instance $F$ is the hard list-coloring problem on the hard edges $S$ with the lists $A(v)$, extended by the blank when $v\in D$. Using the unnormalized joint weight $\rho(F)\,\mathbf 1[x\in\Omega_F]$, the spin marginal is the Potts weight
$$\mu(x)=\prod_{v\ \text{blank}}\lambda_v\prod_{e\ \text{monochromatic}}\beta_e$$
(`Potts.weight_eq_potts`). On each instance, $L_F$ is the forest generator: on every orientation cube of active two-colored trees, the Walsh mode $S$ gets multiplier $1/\min_{C\in S}W_C$ for positive site masses $w$. $J_i(F)$ is the squared current at $i$. The averaged generator is $Lf(x)=\mathbb E[L_Ff(x)\mid x]$, and the effective spare is
$$\sigma^{\mathrm{eff}}_i=|A(i)|-\sum_{e\ni i}(1-\beta_e).$$

## Main declarations

| Result | Lean declaration |
|---|---|
| Retained-current edge toggle: $2\sum_{x\in\Omega^+}(L^-f-L^+f)^2+C^+\le C^-$, where $C^\pm=J^\pm_u+J^\pm_v$ keeps **both** new endpoint charges. The proof uses no genericity of the masses. | [`Potts.toggle`](Potts/Toggle/Main.lean) |
| Signed forest curvature on one hard instance: $\sum_i(\lvert L_i\rvert-\deg_H i)\,J_i\le 2\lVert L_Hf\rVert^2$ in counting measure; the spare may be negative. This is the endpoint theorem transported to state coordinates. | [`Potts.fc`](Potts/Forest/FC.lean) |
| Averaged effective-spare curvature: $\sum_i(\sigma^{\mathrm{eff}}_i+\lambda_i)\,\mathbb E_\rho J_i\le 2\lVert Lf\rVert_\mu^2$, for real $\beta_e\in[0,1]$ and generic positive masses | [`Potts.averaged_curvature`](Potts/Model/Averaged.lean) |
| Gap inequality at arbitrary positive masses: if $\sigma^{\mathrm{eff}}_i+\lambda_i\ge a\,w_i$ at every movable site, then $a\langle f,Lf\rangle_\mu\le 2\lVert Lf\rVert_\mu^2$ | [`Potts.averaged_gap`](Potts/Model/Gap.lean) |
| Zero energy forces invariance under every tree flip of every instance of positive prior | [`Potts.dirichlet_kernel`](Potts/Model/Gap.lean) |
| From the gap inequality to a Poincaré inequality, $a\operatorname{Var}_\mu f\le 2\langle f,Lf\rangle_\mu$, when the kernel is the constants | [`Potts.poincare_of_gap`](Potts/Prob/Poincare.lean) |
| Efron–Stein for independent Bernoulli coordinates | [`Potts.efron_stein`](Potts/Prob/EfronStein.lean) |
| Edge projection estimate: $\sum_{e\in E}\operatorname{Var}(\mathbb E[f\mid X_e])\le \frac{4(q-1)}{a}\operatorname{Var}f$ for masses $w_i\ge\deg_E i$ with $a\,w_i\le\sigma^{\mathrm{eff}}_i$ at movable sites and positive edge factors | [`Potts.edge_projection`](Potts/Mixing/EdgeProjection.lean) |

`Potts/M1.lean` imports exactly these results. [`Check.lean`](Check.lean) prints the axioms of 19 declarations.

## Points of care

- The masses are explicit. The gap needs $\sigma^{\mathrm{eff}}_i+\lambda_i\ge a\,w_i$ for the given masses; a scalar spare bound alone is not enough for nonuniform masses. A single isolated two-label site of mass two has spare two but gap $1/2$.
- *Movable* (`Potts.Movable`) means that some instance of positive prior gives the site two labels. Only permanent pins are exempt: a singleton public list with $\lambda_v=0$, or a site with no public label. A movable singleton list ($\lambda_v>0$) is not exempt.
- The edge toggle keeps the new endpoint currents $C^+$. Without them the averaged edge charge would be only $\beta_e^2C^-$ instead of $\beta_e(\beta_eC^-+(1-\beta_e)C^+)$.
- All flag averages use the unnormalized joint weight with one global normalizer. Zero-weight hard instances need no separate treatment.
- `averaged_gap` handles non-generic masses (unit masses, degree masses) by approximating them from below with generic masses and using the continuity of the generator in the masses. No tie rule for winning trees is needed.

## Sources

The arguments follow an effective-degree flag/forest proof of the three results, together with an independent correctness review of that proof. Docstrings cite sections of the review notes (`FC.md`, `FLAGS.md`, `COUNT.md`, `MIXING.md`, `DISCRETE.md`, `PORTS.md`, `CUT.md`). These notes are not part of this repository. The Lean statements are self-contained.

## Reproducing the checks

Keep the repository layout: this package requires `../spare-one`, which requires `../endpoint/lean`.

```sh
cd potts
lake exe cache get
lake build Potts
lake env lean -j1 Check.lean
lake env lean -j1 --run Replay.lean Potts Potts.toggle Potts.fc Potts.averaged_curvature \
  Potts.averaged_gap Potts.dirichlet_kernel Potts.poincare_of_gap Potts.efron_stein \
  Potts.edge_projection Potts.weight_eq_potts
```

`verify.sh` runs the same commands and rewrites [`verification/axioms.txt`](verification/axioms.txt) and [`verification/replay.txt`](verification/replay.txt). The replay reads every project module reachable from `Potts`, re-checks all project declarations in the Lean kernel (repeated theorem proofs under fresh names), and traverses all dependencies to enforce the axiom policy. The recorded replay checks 5,625 declarations, including 3,708 theorems, in 228 project modules; the 43 Potts modules contribute 772 declarations, including 700 theorems.

## Milestones

| Id | Content | State |
|---|---|---|
| M1a | retained-current edge toggle | **published** |
| M1b | averaged curvature, effective spare, gap, Poincaré | **published** |
| M0 | Jerrum's original proposal rule: comparison with heat bath, positive semidefiniteness, gap transfer, worst-start mixing; Metropolis comparison at positive temperature | in progress |
| M2 | heterogeneous critical single-site heat-bath mixing ($B_e\in[b,1]$, $b>0$), with the homogeneous threshold $q\ge(1-B)\Delta$ as a corollary | in progress (edge projection estimate published) |
| M3a | rotor repair for degree lists and exact zero test, discharging the proliferation hypothesis of `NoSpare.Estimate.list_count` | in progress |
| M3b | heterogeneous List Potts FPRAS with exact zero detection and finite random-bit budgets | in progress (estimation layer done) |
| M4 | approximation hardness, published in layers with explicit premises | in progress |
| M4s | sampling hardness within total variation $1/4$ | in progress |

**Kinds of guarantees.** Lean proves mathematical approximation guarantees about explicit functions of the input and a finite random tape, together with explicit bounds on tape lengths and step counts. Machine running time (a cost model for arithmetic and graph searches) is not formalized.
