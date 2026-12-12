import Endpoint.PaletteFloorAttachChange
import Endpoint.PaletteFloorAttachCount
import Mathlib.Analysis.Complex.ExponentialBounds

/-! # A weighted double count on a fixed exterior -/

open Finset ColoringFiveQuarters Endpoint.Pinning
open scoped Classical
namespace Endpoint.PaletteFloor.Attach

noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {q : ℕ} {Y : Finset V} {s : V} {a r : ℝ}

local notation "A" => (fun x : V → ℕ => (availCard G (unifList q) x s : ℝ))
local notation "w" => (fun x : V → ℕ => siteWeight G (range q) r x s)

private lemma tilt {x : V → ℕ} {p : V × ℕ} (hp : p ∈ pairs G q Y s x) :
    w x ≤ 3 * w (change Y x p) := by
  change Real.exp (-max (A x - r) 0) ≤ 3 * Real.exp (-max (A (change Y x p) - r) 0)
  have hA : A (change Y x p) = A x + 1 := by
    dsimp only
    rw [change_card hp, Nat.cast_add, Nat.cast_one]
  rw [hA]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right Real.exp_one_lt_d9.le (Real.exp_pos _).le |>.trans
    (mul_le_mul_of_nonneg_right (by norm_num) (Real.exp_pos _).le))
  rw [← Real.exp_add, Real.exp_le_exp]
  have h := le_max_left (A x - r) (0 : ℝ)
  have h' := le_max_right (A x - r) (0 : ℝ)
  have : max (A x + 1 - r) 0 ≤ 1 + max (A x - r) 0 := max_le (by linarith) (by linarith)
  linarith

private lemma reverse_bound (hdeg : ∀ v, G.degree v + 2 ≤ q) (ha : 0 < a) (ha' : a ≤ 1/2000)
    (hr : 1 ≤ r) (hr' : 2 * r ≤ a * q / 1000) (x : V → ℕ) (hx : A x ≤ 2 * r + 1) :
    3 * ((reversePairs G q s x).card : ℝ) ≤ a * q ^ 2 / 4000 := by
  have h := Link.neighbor_defects G (unifList q) x s (by
    simpa [unifList] using (show G.degree s ≤ q by have := hdeg s; omega))
  have hcard : ((reversePairs G q s x).card : ℝ) ≤ 2 * A x * A x := by
    unfold reversePairs
    rw [card_product]
    dsimp only
    exact_mod_cast Nat.mul_le_mul_right (availCard G (unifList q) x s) h
  have hx' : A x ≤ a * q / 500 := by linarith
  have hsq := pow_le_pow_left₀ (show 0 ≤ A x by positivity) hx' 2
  have hlin := mul_le_mul_of_nonneg_right ha' (show 0 ≤ a * q ^ 2 by positivity)
  linarith only [hsq, hcard, hlin, show 0 ≤ a * q ^ 2 by positivity]

private lemma forward_bound (z : V → ℕ) (hdeg : ∀ v, G.degree v + 2 ≤ q)
    (ha : 0 < a) (ha' : a ≤ 1/2000) (hr : 1 ≤ r) (hr' : 2 * r ≤ a * q / 1000) :
    let U := pinned G (unifList q) Y z
    let L := U.filter (fun x => A x ≤ 2*r)
    (∑ x ∈ L, ((pairs G q Y s x).card : ℝ) * w x) ≤
      (a * q ^ 2 / 4000) * ∑ x ∈ U, w x := by
  intro U L
  let H := U.filter (fun x => A x ≤ 2*r + 1)
  let S : Finset (Σ _ : V → ℕ, V × ℕ) := L.sigma (pairs G q Y s)
  let T : Finset (Σ _ : V → ℕ, V × ℕ) := H.sigma (reversePairs G q s)
  let F : (Σ _ : V → ℕ, V × ℕ) → (Σ _ : V → ℕ, V × ℕ) :=
    fun p => ⟨change Y p.1 p.2, p.2.1, p.1 p.2.1⟩
  have hi : Set.InjOn F (↑S : Set (Σ _ : V → ℕ, V × ℕ)) := by
    have hinv (p) (hp : p ∈ S) : F (F p) = p := by
      obtain ⟨x,u⟩ := p
      have h := (mem_sigma.mp hp).2
      simp only [F, change_invol h, change_first h]
    exact fun p hp p' hp' he => (hinv p hp).symm.trans ((congrArg F he).trans (hinv p' hp'))
  have hm : S.image F ⊆ T := by
    intro y hy
    obtain ⟨⟨x,p⟩, hx, rfl⟩ := mem_image.mp hy
    obtain ⟨hl,hp⟩ := mem_sigma.mp hx
    obtain ⟨hz,hw⟩ := mem_filter.mp hl
    refine mem_sigma.mpr ⟨mem_filter.mpr ⟨change_pinned hz hp, ?_⟩, change_reverse hp⟩
    change A (change Y x p) ≤ _
    dsimp only
    rw [change_card (x := x) (p := p) hp,Nat.cast_add,Nat.cast_one]
    exact add_le_add_left hw _
  calc
    _ = ∑ p ∈ S, w p.1 := by simp [S,sum_sigma]
    _ ≤ ∑ p ∈ S, 3 * w (F p).1 := sum_le_sum fun p hp => tilt (mem_sigma.mp hp).2
    _ = ∑ p ∈ S.image F, 3 * w p.1 := by rw [sum_image hi]
    _ ≤ ∑ p ∈ T, 3 * w p.1 :=
      sum_le_sum_of_subset_of_nonneg hm fun _ _ _ => mul_nonneg (by norm_num) (attenuate_pos _).le
    _ = ∑ x ∈ H, 3 * ((reversePairs G q s x).card : ℝ) * w x := by
      simp only [T,sum_sigma,sum_const,nsmul_eq_mul]
      exact sum_congr rfl fun _ _ => by ring
    _ ≤ ∑ x ∈ H, (a * q ^ 2 / 4000) * w x := sum_le_sum fun x hx =>
      mul_le_mul_of_nonneg_right (reverse_bound hdeg ha ha' hr hr' x (mem_filter.mp hx).2)
        (attenuate_pos _).le
    _ ≤ _ := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
        fun _ _ _ => (attenuate_pos _).le) (by positivity)

theorem conditional_tail (z : V → ℕ) (hdeg : ∀ v, G.degree v + 2 ≤ q)
    (hq : 0 < q) (ha : 0 < a) (ha' : a ≤ 1/2000)
    (hr : 1 ≤ r) (hr' : 2 * r ≤ a * q / 1000)
    (hl : (q : ℝ) / 100 ≤ (G.neighborFinset s ∩ Y).card)
    (hu : ((G.neighborFinset s ∩ Y).card : ℝ) ≤ (1 - a/2) * q)
    (hb : (boundary G Y : ℝ) ≤ 3/10000 * a * (q : ℝ)^2) :
    finE (pinned G (unifList q) Y z) (fun x => w x) ≤ 2 * Real.exp (-r) := by
  let U := pinned G (unifList q) Y z
  let L := U.filter fun x => A x ≤ 2*r
  have hleft : (a * q ^ 2 / 2000) * (∑ x ∈ L, w x) ≤
      (a * q ^ 2 / 4000) * ∑ x ∈ U, w x := by
    apply le_trans _ (forward_bound (G := G) (Y := Y) (s := s) z hdeg ha ha' hr hr')
    rw [mul_sum]
    refine sum_le_sum fun x hx => mul_le_mul_of_nonneg_right ?_ (attenuate_pos _).le
    exact pairs_lower G q Y s x hdeg ha ha' hl hu hb ((mem_filter.mp hx).2.trans hr')
  have hlow : 2 * (∑ x ∈ L, w x) ≤ ∑ x ∈ U, w x := by
    apply le_of_mul_le_mul_left _ (show 0 < a * q ^ 2 / 4000 by positivity)
    linarith only [hleft]
  have hrest : ∑ x ∈ U \ L, w x ≤ U.card * Real.exp (-r) := by
    calc
      _ ≤ ∑ _x ∈ U \ L, Real.exp (-r) := by
        refine sum_le_sum fun x hx => Real.exp_le_exp.mpr ?_
        obtain ⟨hu,hx⟩ := mem_sdiff.mp hx
        have hh : 2*r < A x := lt_of_not_ge fun e => hx (mem_filter.mpr ⟨hu,e⟩)
        exact neg_le_neg ((show r ≤ A x - r by linarith).trans (le_max_left _ _))
      _ ≤ _ := by
        rw [sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card sdiff_subset))
          (Real.exp_pos _).le
  have hsum : (∑ x ∈ U \ L, w x) + (∑ x ∈ L, w x) = ∑ x ∈ U, w x :=
    sum_sdiff (show L ⊆ U from filter_subset _ _)
  change (∑ x ∈ U, w x) / U.card ≤ _
  by_cases hn : U.Nonempty
  · apply (div_le_iff₀ (by exact_mod_cast card_pos.mpr hn : (0:ℝ) < U.card)).mpr
    linarith only [hlow, hrest, hsum]
  rw [not_nonempty_iff_eq_empty.mp hn, card_empty, Nat.cast_zero, div_zero]
  positivity

end
end Endpoint.PaletteFloor.Attach
