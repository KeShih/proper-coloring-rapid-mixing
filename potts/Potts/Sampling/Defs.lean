import Potts.Model.Defs

/-! # The implementable sampler for the flag-averaged List Potts law

Target law: `π(x) ∝ weight G β lam A p x` on `states A p` (FLAGS.md §1), with
unit masses. One step of the **ideal kernel** from `x`:

1. draw the flags `F = (S, D)` from their conditional law given `x`
   (`flagLaw (edgeProb x) (siteProb x)`): an edge of `G` is hard with
   probability `1 - β e` unless it is monochromatic in `x` (then it is soft);
   a site carries an enabled blank with probability `lam v`, or surely if
   `x` is blank there;
2. with probability `1/2` hold;
3. otherwise pick an ordered label pair `(a, b) ∈ [0, 2^r)²` uniformly, a
   threshold `k ∈ {1, …, n+1}` with probability `thr (n+1) k`
   (`P(k ≥ m) = 1/m`), and `n` fair coins `c`; flip every active
   `(a,b)`-tree of the instance `F` with at most `k` sites whose coins have
   odd parity (`move`).

Averaged over the coins this refreshes all small trees (`refresh`); averaged
over the threshold it applies the pair operator with multiplier
`1 / min_{D ∈ S} |D|` (unit masses); summed over the ordered pairs it gives
twice the forest generator. Hence the kernel is `I - L / 4^r` for the flag
averaged generator `L` (`Potts.Sampling.kernel_apply`).

The **implemented kernel** reads one `Ticket` of fair bits: the Bernoulli
flags and the threshold are rounded down on the dyadic grid of denominator
`2^D` (`roundDown`, `thrOf`); the hold coin, the pair and the coins are
exact. Rounding keeps the probabilities `0` and `1` exact.
-/

open Finset ColoringFiveQuarters

namespace Potts.Sampling

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Product Bernoulli law of the set `U` of coordinates that are on. -/
def bprod {ι : Type*} [Fintype ι] [DecidableEq ι] (π : ι → ℝ) (U : Finset ι) : ℝ :=
  ∏ i, if i ∈ U then π i else 1 - π i

/-- Threshold law on `{1, …, N}`: `1/k - 1/(k+1)` below `N` and `1/N` at `N`,
so that the threshold is at least `m` with probability `1/m`. -/
def thr (N k : ℕ) : ℝ := 1 / (k : ℝ) - if k < N then 1 / ((k : ℝ) + 1) else 0

/-- Number of thresholds. Every tree has at most `n < n + 1` sites. -/
abbrev nThr (V : Type*) [Fintype V] : ℕ := Fintype.card V + 1

section Instance

variable (H : SimpleGraph V) [DecidableRel H.Adj] (L : V → Finset ℕ)

/-- Active `(a,b)`-trees with at most `k` sites. -/
def small (x : V → ℕ) (a b k : ℕ) : Finset (Finset V) :=
  (trees H L x a b).filter fun D => D.card ≤ k

/-- The small trees flipped by the coins `c`: those whose coins have odd parity. -/
def chosen (x : V → ℕ) (a b k : ℕ) (c : V → Bool) : Finset (Finset V) :=
  (small H L x a b k).filter fun D => Odd (D.filter fun v => c v = true).card

/-- Refreshing all trees with at most `k` sites, as an average over the coins. -/
def refresh (f : (V → ℕ) → ℝ) (x : V → ℕ) (a b k : ℕ) : ℝ :=
  (∑ c : V → Bool, f (flip x a b (chosen H L x a b k c))) / 2 ^ Fintype.card V

end Instance

section Chain

variable (G : SimpleGraph V) [DecidableRel G.Adj] (β : Sym2 V → ℝ) (lam : V → ℝ)
  (A : V → Finset ℕ) (p r : ℕ)

/-- Conditional probability, given `x`, that the edge `e` is hard. -/
def edgeProb (x : V → ℕ) (e : Sym2 V) : ℝ :=
  if e ∈ G.edgeFinset ∧ e ∉ mono G x then 1 - β e else 0

/-- Conditional probability, given `x`, that the blank of `v` is enabled. -/
def siteProb (x : V → ℕ) (v : V) : ℝ := if v ∈ blanks p x then 1 else lam v

/-- Product law of the flags `F = (S, D)` with edge and site probabilities. -/
def flagLaw (πE : Sym2 V → ℝ) (πV : V → ℝ) (F : Finset (Sym2 V) × Finset V) : ℝ :=
  bprod πE F.1 * bprod πV F.2

/-- One move in the flag instance `F`: flip the chosen small trees. -/
def move (F : Finset (Sym2 V) × Finset V) (x : V → ℕ) (a b k : ℕ) (c : V → Bool) :
    V → ℕ :=
  flip x a b (chosen (hard F.1) (flagList A p F.2) x a b k c)

/-- The step kernel in the instance `F`, with threshold law `τ`: hold with probability
`1/2`, otherwise an ordered pair below `2^r`, a threshold and the coins. -/
def moveKernel (τ : ℕ → ℝ) (F : Finset (Sym2 V) × Finset V) (x y : V → ℕ) : ℝ :=
  1 / 2 * (if x = y then 1 else 0) +
    1 / 2 * ((∑ a : Fin (2 ^ r), ∑ b : Fin (2 ^ r), ∑ k ∈ Icc 1 (nThr V), τ k *
      ((∑ c : V → Bool, if move A p F x a b k c = y then (1 : ℝ) else 0) /
        2 ^ Fintype.card V)) / 4 ^ r)

/-- The step kernel with flag probabilities `πE x`, `πV x` and threshold law `τ`. -/
def kernelWith (πE : (V → ℕ) → Sym2 V → ℝ) (πV : (V → ℕ) → V → ℝ) (τ : ℕ → ℝ)
    (x y : V → ℕ) : ℝ :=
  ∑ F : Finset (Sym2 V) × Finset V, flagLaw (πE x) (πV x) F * moveKernel A p r τ F x y

/-- The ideal kernel. -/
def kernel (x y : V → ℕ) : ℝ :=
  kernelWith A p r (edgeProb G β) (siteProb lam p) (thr (nThr V)) x y

/-- States of positive weight: the state space of the ideal chain. -/
def supp : Finset (V → ℕ) := (states A p).filter fun x => 0 < weight G β lam A p x

/-! ### Dyadic implementation -/

/-- Round a probability down to the dyadic grid of denominator `2^D`. -/
def roundDown (D : ℕ) (q : ℝ) : ℝ := (⌊q * 2 ^ D⌋₊ : ℝ) / 2 ^ D

/-- The threshold read from a block `u` of `D` bits: `min N ⌊2^D / (u+1)⌋`. -/
def thrOf (D N : ℕ) (u : Fin (2 ^ D)) : ℕ := min N (2 ^ D / (u.val + 1))

/-- The law of the implemented threshold. -/
def thrRound (D N k : ℕ) : ℝ :=
  ((univ.filter fun u : Fin (2 ^ D) => thrOf D N u = k).card : ℝ) / 2 ^ D

/-- The implemented kernel: rounded flag probabilities and threshold law. -/
def implKernel (D : ℕ) (x y : V → ℕ) : ℝ :=
  kernelWith A p r (fun x e => roundDown D (edgeProb G β x e))
    (fun x v => roundDown D (siteProb lam p x v)) (thrRound D (nThr V)) x y

end Chain

/-- The fair bits read by one step: `D`-bit blocks for the edge flags, the site
flags and the threshold, one hold coin, two `r`-bit labels, and `n` coins. -/
abbrev Ticket (V : Type*) (r D : ℕ) : Type _ :=
  (Sym2 V → Fin (2 ^ D)) × (V → Fin (2 ^ D)) × Bool × Fin (2 ^ r) × Fin (2 ^ r) ×
    Fin (2 ^ D) × (V → Bool)

/-- Number of fair bits read by one step. -/
def bitsPerStep (V : Type*) [Fintype V] (r D : ℕ) : ℕ :=
  Fintype.card (Sym2 V) * D + Fintype.card V * D + 1 + r + r + D + Fintype.card V

section Step

variable (G : SimpleGraph V) [DecidableRel G.Adj] (β : Sym2 V → ℝ) (lam : V → ℝ)
  (A : V → Finset ℕ) (p r D : ℕ)

/-- The flags read from a ticket: thresholds against the rounded probabilities. -/
def ticketFlags (x : V → ℕ) (ω : Ticket V r D) : Finset (Sym2 V) × Finset V :=
  (univ.filter fun e => (ω.1 e).val < ⌊edgeProb G β x e * 2 ^ D⌋₊,
    univ.filter fun v => (ω.2.1 v).val < ⌊siteProb lam p x v * 2 ^ D⌋₊)

/-- One implemented step, a deterministic function of the state and a ticket. -/
def tstep (x : V → ℕ) (ω : Ticket V r D) : V → ℕ :=
  if ω.2.2.1 then x
  else move A p (ticketFlags G β lam p r D x ω) x ω.2.2.2.1 ω.2.2.2.2.1
    (thrOf D (nThr V) ω.2.2.2.2.2.1) ω.2.2.2.2.2.2

end Step

end

end Potts.Sampling
