import Endpoint.ExploreTreeAtomSum

/-! # Prices for discovery through a specified position

An island entrance fixes a row and leaves all satellites unrestricted.
A satellite entrance leaves the full island unrestricted and fixes one
of the singleton positions to be a user.
-/

namespace Endpoint.Explore.BlockLayout

open Finset Real

variable {I S B C V : Type*} {U : I → Type*} [DecidableEq I] [DecidableEq S]
  [DecidableEq V] [∀ i, Fintype (U i)]

/-- Bounds for a block entered at a specified row or singleton site. -/
structure LocalPrices (G : BlockLayout I S B) (P : Finset C) (w : ∀ i, U i → ℝ)
    (p : S → ℝ) (rows : ∀ i, U i → Finset V) (site : S ↪ V) (r : V → ℝ) : Prop where
  island : ∀ b (i : ↥(G.islands b)) (v : V),
    (∑ z : G.Shape U P b with v ∈ rows i (z.1 i), G.weight w p ⟨b,z⟩) ≤ r v
  singleton : ∀ b (s : ↥(G.sites b)),
    (∑ z : G.Shape U P b with (z.2 s).isSome, G.weight w p ⟨b,z⟩) ≤ r (site s)

private theorem satellite_product {D : Type*} (T : Finset D)
    (f : D → ℝ) (hf : ∀ s, 0 ≤ f s) {L : ℝ} (hL : ∑ s ∈ T, f s ≤ L) :
    ∏ s ∈ T, (1 + f s) ≤ exp L := by
  refine le_trans ?_ (exp_le_exp.mpr hL)
  rw [exp_sum]
  exact prod_le_prod (fun s _ => add_nonneg zero_le_one (hf s))
    (fun s _ => (add_comm _ _).le.trans (add_one_le_exp _))

variable (G : BlockLayout I S B) (P : Finset C) (w : ∀ i, U i → ℝ)
  (p : S → ℝ) (rows : ∀ i, U i → Finset V) (site : S ↪ V) (r : V → ℝ)

/-- A root with no mandatory entrance can use the full product bound. -/
theorem unforced_weight_le (b : B) (hw : ∀ i z, 0 ≤ w i z) (hp : ∀ s, 0 ≤ p s)
    {A L : ℝ} (hA : (∏ i : ↥(G.islands b), ∑ t, w i t) ≤ A)
    (hL : (∑ s : ↥(G.sites b), (P.card : ℝ) * p s) ≤ L) :
    (∑ z : G.Shape U P b, G.weight w p ⟨b, z⟩) ≤ A * exp L := by
  rw [G.sum_shape P b w p]
  have hn : 0 ≤ ∏ i : ↥(G.islands b), ∑ t, w i t :=
    prod_nonneg fun i _ => sum_nonneg fun t _ => hw i t
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hA (exp_pos _).le)
  exact mul_le_mul_of_nonneg_left (satellite_product (D := ↥(G.sites b)) _ _
    (fun s => mul_nonneg (Nat.cast_nonneg _) (hp s)) hL) hn

/-- For an island entrance only the forced island factor is needed.
For a singleton entrance the island factor may include its empty support. -/
theorem LocalPrices.of_entrances (A L : B → ℝ) (R : I → V → ℝ)
    (hw : ∀ i z, 0 ≤ w i z) (hp : ∀ s, 0 ≤ p s)
    (hcard : ∀ b, (G.islands b).card ≤ 1)
    (hA : ∀ b, (∏ i : ↥(G.islands b), ∑ t, w i t) ≤ A b)
    (hR : ∀ i v, (∑ t with v ∈ rows i t, w i t) ≤ R i v)
    (hL : ∀ b, (G.islands b).Nonempty → (∑ s : ↥(G.sites b), (P.card : ℝ) * p s) ≤ L b)
    (hrest : ∀ b (s : ↥(G.sites b)),
      (∑ t ∈ univ.erase s, (P.card : ℝ) * p t) ≤ L b)
    (hi : ∀ b (i : ↥(G.islands b)) v, R i v * exp (L b) ≤ r v)
    (hs : ∀ b (s : ↥(G.sites b)), A b * (P.card * p s * exp (L b)) ≤ r (site s)) :
    LocalPrices G P w p rows site r := by
  have hprod (b : B) (T : Finset ↥(G.sites b))
      (hT : (∑ s ∈ T, (P.card : ℝ) * p s) ≤ L b) :
      (∏ s ∈ T, (1 + (P.card : ℝ) * p s)) ≤ exp (L b) :=
    satellite_product T _ (fun s => mul_nonneg (Nat.cast_nonneg _) (hp s)) hT
  constructor
  · intro b i v
    have he : univ.erase i = ∅ := by
      refine eq_empty_iff_forall_notMem.mpr fun j hj => ?_
      exact (mem_erase.mp hj).1
        (Subtype.ext (card_le_one_iff.mp (hcard b) j.property i.property))
    rw [G.sum_shape_hit_island P b w p i (fun t => v ∈ rows i t), he, prod_empty, mul_one]
    refine le_trans ?_ ((mul_le_mul_of_nonneg_right (hR i v) (exp_pos _).le).trans (hi b i v))
    exact mul_le_mul_of_nonneg_left (hprod b _ (hL b ⟨i, i.property⟩))
      (sum_nonneg fun t _ => hw i t)
  · intro b s
    rw [G.sum_shape_hit_site P b w p s]
    have hq := mul_nonneg (Nat.cast_nonneg (α := ℝ) P.card) (hp s)
    refine le_trans ?_ ((mul_le_mul_of_nonneg_right (hA b)
      (mul_nonneg hq (exp_pos _).le)).trans (hs b s))
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hprod b _ (hrest b s)) hq)
      (prod_nonneg fun i _ => sum_nonneg fun t _ => hw i t)

/-- A common singleton budget can be used for both entrance types. -/
theorem LocalPrices.of_bounds (A L : B → ℝ) (R : I → V → ℝ)
    (hw : ∀ i z, 0 ≤ w i z) (hp : ∀ s, 0 ≤ p s)
    (hcard : ∀ b, (G.islands b).card ≤ 1)
    (hA : ∀ b, (∏ i : ↥(G.islands b), ∑ t, w i t) ≤ A b)
    (hR : ∀ i v, (∑ t with v ∈ rows i t, w i t) ≤ R i v)
    (hL : ∀ b, (∑ s : ↥(G.sites b), (P.card : ℝ) * p s) ≤ L b)
    (hi : ∀ b (i : ↥(G.islands b)) v, R i v * exp (L b) ≤ r v)
    (hs : ∀ b (s : ↥(G.sites b)), A b * (P.card * p s * exp (L b)) ≤ r (site s)) :
    LocalPrices G P w p rows site r := by
  refine LocalPrices.of_entrances G P w p rows site r A L R hw hp hcard hA hR
    (fun b _ => hL b) ?_ hi hs
  intro b s
  refine le_trans ?_ (hL b)
  exact sum_le_sum_of_subset_of_nonneg (erase_subset _ _) fun t _ _ =>
    mul_nonneg (Nat.cast_nonneg _) (hp t)

/-- Forced island prices only need to be verified at actual island rows. -/
theorem LocalPrices.of_row_bounds (Y : I → Finset V) (A L : B → ℝ) (R : I → V → ℝ)
    (hw : ∀ i z, 0 ≤ w i z) (hp : ∀ s, 0 ≤ p s) (hr : ∀ v, 0 ≤ r v)
    (hY : ∀ i t, rows i t ⊆ Y i) (hcard : ∀ b, (G.islands b).card ≤ 1)
    (hA : ∀ b, (∏ i : ↥(G.islands b), ∑ t, w i t) ≤ A b)
    (hR : ∀ i, ∀ v ∈ Y i, (∑ t with v ∈ rows i t, w i t) ≤ R i v)
    (hL : ∀ b, (∑ s : ↥(G.sites b), (P.card : ℝ) * p s) ≤ L b)
    (hi : ∀ b (i : ↥(G.islands b)), ∀ v ∈ Y i, R i v * exp (L b) ≤ r v)
    (hs : ∀ b (s : ↥(G.sites b)), A b * (P.card * p s * exp (L b)) ≤ r (site s)) :
    LocalPrices G P w p rows site r := by
  refine LocalPrices.of_bounds G P w p rows site r A L (fun i v =>
    if v ∈ Y i then R i v else 0) hw hp hcard hA ?_ hL ?_ hs
  · intro i v
    split
    · exact hR i v ‹_›
    · rename_i h
      have hn (t : U i) : v ∉ rows i t := fun hv => h (hY i t hv)
      simp [hn]
  · intro b i v
    split
    · exact hi b i v ‹_›
    · simpa using hr v

end Endpoint.Explore.BlockLayout
