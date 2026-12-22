import Endpoint.TreeColors
import Endpoint.Recurrence

/-! # Pinning by observed colors under the tree bound -/

open Finset ColoringFiveQuarters
namespace Endpoint.TruePin
open Pinning
noncomputable section

variable {V C : Type*} [Fintype V] [DecidableEq V] [DecidableEq C]
    {G : SimpleGraph V} [DecidableRel G.Adj] {L : V → Finset C}

def Admissible (G : SimpleGraph V) [DecidableRel G.Adj] (L : V → Finset C) :=
  ∀ i, (L i).card ≤ 1 ∨ G.degree i + 2 ≤ (L i).card

def excess (G : SimpleGraph V) [DecidableRel G.Adj] (L : V → Finset C) (i : V) : ℝ :=
  (L i).card - (G.degree i : ℝ)

omit [DecidableEq C] [DecidableEq V] in
private lemma positive_mass (hL : Admissible G L) {x y : V → C}
    (hx : ∀ j, x j ∈ L j) (hy : ∀ j, y j ∈ L j)
    {i : V} (hi : x i ≠ y i) : 0 < excess G L i := by
  rcases hL i with h | h
  · exact (hi (card_le_one.mp h _ (hx i) _ (hy i))).elim
  unfold excess
  exact sub_pos.mpr (by exact_mod_cast (show G.degree i < (L i).card by omega))

private lemma charge (hL : Admissible G L) (H : Finset V)
    (hH : ∀ i ∈ H, 0 < excess G L i) (u : V → C → ℝ)
    {σ x y : V → C} (he : (x,y) ∈ inversions G L univ σ) :
    ((∑ i ∈ H, u i (x i)) - ∑ i ∈ H, u i (y i))^2 /
      (∑ i ∈ changed univ x y, excess G L i) ≤
      ∑ i ∈ H, (u i (x i) - u i (y i))^2 / excess G L i := by
  obtain ⟨⟨hx,hy⟩,_⟩ := mem_inversions.mp he
  have hpos (i) (hi : i ∈ changed univ x y) := positive_mass hL
    ((mem_Ω_iff ..).mp (mem_filter.mp hx).1).1
    ((mem_Ω_iff ..).mp (mem_filter.mp hy).1).1 (mem_filter.mp hi).2
  let w (i : V) := if i ∈ H then excess G L i else 1
  have hw (i) : 0 < w i := by
    unfold w
    split
    · exact hH i (by assumption)
    · norm_num
  have h₀ := inversion_cauchy H x y u w hw
  have h₁ (i) (hi : i ∈ H) : w i = excess G L i := if_pos hi
  have hd : (∑ i ∈ changed H x y, w i) ≤ ∑ i ∈ changed univ x y, excess G L i := by
    rw [sum_congr (rfl : changed H x y = _) (fun i hi => h₁ i (mem_filter.mp hi).1)]
    exact sum_le_sum_of_subset_of_nonneg
      (fun i hi => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hi).2⟩)
      fun i hi _ => (hpos i hi).le
  refine le_trans ?_ (h₀.trans_eq (sum_congr rfl fun i hi => by rw [h₁ i hi]))
  by_cases h : (changed H x y).Nonempty
  · exact div_le_div_of_nonneg_left (sq_nonneg _) (sum_pos (fun i _ => hw i) h) hd
  · have heq : (∑ i ∈ H, u i (x i)) = ∑ i ∈ H, u i (y i) := by
      refine sum_congr rfl fun i hi => congrArg (u i) ?_
      by_contra hn
      exact h ⟨i, mem_filter.mpr ⟨hi,hn⟩⟩
    simp [heq]

/-- A tree estimate gives the additive bound on the candidate set alone.
Already fixed vertices may have singleton lists. -/
theorem additive (hL : Admissible G L) (ht : RootTreeBound G L) (hne : (Ω G L).Nonempty)
    (H : Finset V) (hH : ∀ i ∈ H, 0 < excess G L i) (u : V → C → ℝ) :
    finVar (Ω G L) (fun x => ∑ i ∈ H, u i (x i)) ≤
      ∑ i ∈ H, ((L i).card : ℝ) / excess G L i *
        finVar (Ω G L) (fun x => u i (x i)) := by
  obtain ⟨σ,hσ⟩ := hne
  refine (ht σ hσ _).trans ?_
  refine le_trans (div_le_div_of_nonneg_right (sum_le_sum fun e he =>
    charge hL H hH u he) (by positivity)) ?_
  rw [sum_comm, sum_div]
  apply sum_le_sum
  intro i hi
  let T := Ω G L
  let a := finE T fun x => u i (x i)
  let z := fun c => u i c - a
  have hc := site_cost G L σ (mem_univ i) z
  have hp : pinned G L univ σ = T := by simp [pinned,T]
  have hr : Pinning.residual G L univ σ i = L i := by
    have h : G.neighborFinset i \ univ = ∅ := by ext; simp
    simp [Pinning.residual,h]
  dsimp only at hc
  rw [hp, hr] at hc
  have hh := hc.trans (pairCost_le T (fun x => x i) (L i)
    (fun τ hτ => ((mem_Ω_iff ..).mp hτ).1 i) z)
  simp only [z,sub_sub_sub_cancel_right] at hh
  have hpos := hH i hi
  rw [← sum_div]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hh
    (by positivity : 0 ≤ 1 / (2 * excess G L i)) |>.trans_eq ?_)
  · unfold T
    exact le_of_eq (by ring)
  · change 2 * ((L i).card : ℝ) * finVar T (fun x => u i (x i)) * _ = _
    unfold T
    ring

/-- Weighted loss to revealing one observed coordinate. -/
theorem weighted (hL : Admissible G L) (ht : RootTreeBound G L) (hne : (Ω G L).Nonempty)
    (H : Finset V) (hH : ∀ i ∈ H, 0 < excess G L i) (f : (V → C) → ℝ) :
    ∑ i ∈ H, excess G L i / (L i).card *
      finVar (Ω G L) (given (Ω G L) (fun x => x i) f) ≤ finVar (Ω G L) f := by
  refine dual_of_additive (Ω G L) H (fun i x => x i)
    (fun i => excess G L i / (L i).card) (fun i => (L i).card / excess G L i)
    (fun i hi => div_nonneg (hH i hi).le (by positivity)) ?_
    (additive hL ht hne H hH) f
  intro i hi
  have he := hH i hi
  have hc : (0 : ℝ) < (L i).card := by
    unfold excess at he
    linarith [Nat.cast_nonneg (α := ℝ) (G.degree i)]
  exact le_of_eq (by field_simp)

/-- List update for observing the actual color at i. -/
def fixAt (L : V → Finset C) (i : V) (x : V → C) : V → Finset C :=
  Function.update L i {x i}

lemma fix_space {x : V → C} (hx : x ∈ Ω G L) (i : V) :
    Ω G (fixAt L i x) = (Ω G L).filter fun z => z i = x i := by
  ext y
  rw [mem_filter, mem_Ω_iff, mem_Ω_iff]
  constructor
  · rintro ⟨hl, he⟩
    have hi : y i = x i := by simpa [fixAt] using hl i
    refine ⟨⟨fun j => ?_,he⟩,hi⟩
    by_cases hj : j = i
    · subst j
      rw [hi]
      exact ((mem_Ω_iff ..).mp hx).1 i
    · simpa [fixAt,hj] using hl j
  · rintro ⟨⟨hl,he⟩,hi⟩
    refine ⟨fun j => ?_,he⟩
    by_cases hj : j = i
    · simp [fixAt,hj,hi]
    · simpa [fixAt,hj] using hl j

/-- Average first over an observed coloring, then over the chosen vertex. -/
def observe (G : SimpleGraph V) [DecidableRel G.Adj] (L : V → Finset C)
    (H : Finset V) (f : (V → C) → ℝ) : ℝ :=
  finE H fun i => finE (Ω G L) fun x => finVar (Ω G (fixAt L i x)) f

def Good (G : SimpleGraph V) [DecidableRel G.Adj] (L : V → Finset C)
    (H : Finset V) (c : ℝ) := ∀ i ∈ H, 0 < excess G L i ∧ c ≤ excess G L i / (L i).card

omit [DecidableEq V] [DecidableEq C] in
lemma good_of_spare {H : Finset V} {q c : ℝ} (hq : 0 < q) (hc : 0 < c)
    (hsize : ∀ i ∈ H, ((L i).card : ℝ) ≤ q)
    (hspare : ∀ i ∈ H, c * q ≤ excess G L i) : Good G L H c := by
  intro i hi
  have h := hspare i hi
  have he := (mul_pos hc hq).trans_le h
  have hp : (0 : ℝ) < (L i).card := by
    unfold excess at he
    linarith [Nat.cast_nonneg (α := ℝ) (G.degree i)]
  exact ⟨he,(le_div_iff₀ hp).mpr ((mul_le_mul_of_nonneg_left (hsize i hi) hc.le).trans h)⟩

theorem retain (hL : Admissible G L) (ht : RootTreeBound G L) (hne : (Ω G L).Nonempty)
    {H : Finset V} (hH : H.Nonempty) {c : ℝ} (hc : 0 < c) (hg : Good G L H c)
    (f : (V → C) → ℝ) :
    (1 - 1 / (c * H.card)) * finVar (Ω G L) f ≤ observe G L H f := by
  let loss (i : V) := finVar (Ω G L) (given (Ω G L) (fun x => x i) f)
  have hbound : c * (∑ i ∈ H, loss i) ≤ finVar (Ω G L) f := by
    rw [mul_sum]
    refine le_trans (sum_le_sum fun i hi =>
      mul_le_mul_of_nonneg_right (hg i hi).2 (finVar_nonneg _ _)) ?_
    exact weighted hL ht hne H (fun i hi => (hg i hi).1) f
  have hi (i : V) : finE (Ω G L) (fun x => finVar (Ω G (fixAt L i x)) f) =
      finVar (Ω G L) f - loss i := by
    unfold loss
    rw [total_variance hne]
    exact finE_congr _ fun x hx => by rw [fix_space hx]
  unfold observe
  simp_rw [hi]
  rw [finE_sub, finE_const H hH, sub_mul, one_mul, sub_le_sub_iff_left]
  have hh : (0:ℝ) < H.card := Nat.cast_pos.mpr (card_pos.mpr hH)
  unfold finE
  rw [one_div, inv_mul_eq_div]
  field_simp
  exact (mul_comm _ _).trans_le hbound

/-- Repeated observation without replacement, using the conditional
uniform coloring law at every step. -/
def run (G : SimpleGraph V) [DecidableRel G.Adj] (f : (V → C) → ℝ) :
    ℕ → (V → Finset C) → Finset V → ℝ
  | 0, L, _ => finVar (Ω G L) f
  | k+1, L, H => finE H fun i => finE (Ω G L) fun x =>
      run G f k (fixAt L i x) (H.erase i)

lemma run_nonneg (f : (V → C) → ℝ) (k : ℕ) (H : Finset V) :
    0 ≤ run G f k L H := by
  induction k generalizing L H with
  | zero => exact finVar_nonneg _ _
  | succ k ih => exact finE_nonneg _ fun _ _ => finE_nonneg _ fun _ _ => ih _

/-- Pinning leaves all other lists unchanged, so the same spare fraction
is available in the next step of the random order. -/
lemma run_step (tree : ∀ J : V → Finset C, Admissible G J → RootTreeBound G J)
    (hL : Admissible G L) (hne : (Ω G L).Nonempty) {H : Finset V}
    {c : ℝ} (hc : 0 < c) (hg : Good G L H c) (f : (V → C) → ℝ) (k : ℕ)
    (hk : k < H.card) :
    (1 - 1 / (c * ((H.card - k : ℕ) : ℝ))) * run G f k L H ≤
      run G f (k+1) L H := by
  induction k generalizing H L with
  | zero =>
    rw [Nat.sub_zero]
    exact retain hL (tree L hL) hne (card_pos.mp hk) hc hg f
  | succ k ih =>
    rw [run,run,← finE_smul]
    refine finE_mono H (fun i hi => ?_)
    rw [← finE_smul]
    refine finE_mono _ (fun x hx => ?_)
    have hJ : Admissible G (fixAt L i x) := by
      intro j
      by_cases hj : j = i
      · left; simp [fixAt,hj]
      · simpa [fixAt,hj] using hL j
    have hne' : (Ω G (fixAt L i x)).Nonempty := by
      rw [fix_space hx]
      exact ⟨x,mem_filter.mpr ⟨hx,rfl⟩⟩
    have hgood : Good G (fixAt L i x) (H.erase i) c := by
      intro j hj
      obtain ⟨hji,hj⟩ := mem_erase.mp hj
      simpa [excess,fixAt,hji] using hg j hj
    have hs := card_erase_of_mem hi
    have h := ih hJ hne' hgood (by omega)
    rw [show (H.erase i).card - k = H.card - (k+1) by omega] at h
    exact h

/-- Expected variance when k candidates remain. -/
def remaining (G : SimpleGraph V) [DecidableRel G.Adj] (L : V → Finset C)
    (H : Finset V) (f : (V → C) → ℝ) (k : ℕ) := run G f (H.card - k) L H

theorem remaining_step (tree : ∀ J : V → Finset C, Admissible G J → RootTreeBound G J)
    (hL : Admissible G L) (hne : (Ω G L).Nonempty) {H : Finset V}
    {c : ℝ} (hc : 0 < c) (hg : Good G L H c) (f : (V → C) → ℝ) (k : ℕ)
    (hk : k < H.card) :
    (1 - 1 / (c * ((k : ℝ) + 1))) * remaining G L H f (k+1) ≤ remaining G L H f k := by
  have h := run_step tree hL hne hc hg f (H.card - (k+1)) (by omega)
  rw [show H.card - (H.card - (k+1)) = k+1 by omega,
    show H.card - (k+1) + 1 = H.card - k by omega,Nat.cast_add,Nat.cast_one] at h
  exact h

theorem polynomial_retention (tree : ∀ J : V → Finset C, Admissible G J → RootTreeBound G J)
    (hL : Admissible G L) (hne : (Ω G L).Nonempty) {H : Finset V}
    {c : ℝ} (hc : 0 < c) (hg : Good G L H c) (f : (V → C) → ℝ)
    {k₀ D : ℕ} (hstart : 2 ≤ c * ((k₀ : ℝ) + 1)) (hD : 2 ≤ c * D) :
    finVar (Ω G L) f ≤ ((H.card : ℝ) + 1)^D *
      remaining G L H f (min H.card k₀) := by
  have h := Recurrence.pins (remaining G L H f) H.card k₀ D hc hstart hD
    (fun _ _ => run_nonneg _ _ _) (fun k _ hk => remaining_step tree hL hne hc hg f k hk)
  simpa only [remaining,Nat.sub_self,run] using h

end
end Endpoint.TruePin
