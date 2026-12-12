import Endpoint.ExploreTreeAtomForce
import Endpoint.ExploreWeights

/-! # From island moments to prices for a tilted discovery step

The price of an island entered through a satellite depends on the total
contact charge of the island. For a specified island row the larger
moment at that row suffices.
-/

namespace Endpoint.Explore.BlockLayout

open Finset Real

variable {I S B C V : Type*} {U : I → Type*} [DecidableEq I] [DecidableEq S]
  [DecidableEq V] [∀ i, Fintype (U i)]
  (G : BlockLayout I S B) (P : Finset C) (w : ∀ i, U i → ℝ)
  (p : S → ℝ) (rows : ∀ i, U i → Finset V) (site : S ↪ V) (r : V → ℝ)

/-- The satellite budget is needed for the full block only when it
contains an island. For a singleton entrance exclude its forced site,
so a block consisting of one singleton can take zero budget. -/
theorem LocalPrices.of_moments (Y : I → Finset V) (u : ℝ) (L' : V → ℝ)
    (cap base M : I → ℝ) (A L : B → ℝ)
    (hw : ∀ i z, 0 ≤ w i z) (hp : ∀ s, 0 ≤ p s) (hr : ∀ v, 0 ≤ r v)
    (hY : ∀ i t, rows i t ⊆ Y i) (hcard : ∀ b, (G.islands b).card ≤ 1)
    (hlo : ∀ i, ∀ v ∈ Y i, 0 ≤ L' v) (hcap : ∀ i, ∀ v ∈ Y i, L' v ≤ cap i)
    (hm : ∀ i, (∑ z, w i z * exp (u * (rows i z).card)) ≤ base i)
    (hh : ∀ i, ∀ v ∈ Y i, hit (w i) (rows i) (u + cap i) v ≤ M i)
    (hA : ∀ b, (∏ i : ↥(G.islands b), (base i + M i * ∑ v ∈ Y i, L' v)) ≤ A b)
    (hL : ∀ b, (G.islands b).Nonempty →
      (∑ s : ↥(G.sites b), P.card * (p s * exp (u + L' (site s)))) ≤ L b)
    (hrest : ∀ b (s : ↥(G.sites b)),
      (∑ t ∈ univ.erase s, P.card * (p t * exp (u + L' (site t)))) ≤ L b)
    (hi : ∀ b (i : ↥(G.islands b)), ∀ v ∈ Y i, M i * exp (L b) ≤ r v)
    (hs : ∀ b (s : ↥(G.sites b)),
      A b * (P.card * (p s * exp (u + L' (site s))) * exp (L b)) ≤ r (site s)) :
    LocalPrices G P
      (fun i z => w i z * exp (u * (rows i z).card + ∑ v ∈ rows i z, L' v))
      (fun s => p s * exp (u + L' (site s))) rows site r := by
  refine LocalPrices.of_entrances G P _ _ rows site r A L
    (fun i v => if v ∈ Y i then M i else 0)
    (fun i t => mul_nonneg (hw i t) (exp_pos _).le)
    (fun s => mul_nonneg (hp s) (exp_pos _).le) hcard ?_ ?_ hL hrest ?_ hs
  · intro b
    refine le_trans ?_ (hA b)
    refine prod_le_prod
      (fun i _ => sum_nonneg fun t _ => mul_nonneg (hw i t) (exp_pos _).le) ?_
    intro i _
    exact island_unforced (Y i) (w i) (rows i) L' u (cap i) (base i) (M i)
      (hw i) (hY i) (hlo i) (hcap i) (hm i) (hh i)
  · intro i v
    split
    · exact (island_forced (Y i) (w i) (rows i) L' u (cap i) v
        (hw i) (hY i) (hcap i)).trans (hh i v ‹_›)
    · rename_i h
      have hn (t : U i) : v ∉ rows i t := fun hv => h (hY i t hv)
      simp [hn]
  · intro b i v
    split
    · exact hi b i v ‹_›
    · simpa using hr v

end Endpoint.Explore.BlockLayout
