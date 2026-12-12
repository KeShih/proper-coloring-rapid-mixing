import Endpoint.JointReport

/-! # Disjoint categorical masks in §8.1 -/

open Finset

noncomputable section

namespace Endpoint.JointReport

variable {V T : Type*} [Fintype V] [DecidableEq V] [Fintype T] [DecidableEq T]
  (s : Finset V)

def mask (t : T) (w : V → T) := s.filter fun i => w i = t

omit [Fintype V] [Fintype T] [DecidableEq V] in
lemma disjoint_mask {t u : T} (h : t ≠ u) (w : V → T) :
    Disjoint (mask s t w) (mask s u w) :=
  disjoint_left.mpr fun _ hi hj => h ((mem_filter.mp hi).2.symm.trans (mem_filter.mp hj).2)

private lemma atom (p : T → ℝ) (hp : ∑ t, p t = 1) (t : T) {Q : Finset V}
    (hQ : Q ⊆ s) :
    ∑ w : V → T with mask s t w = Q, ∏ i, p (w i) = Thinning.prob s (p t) Q := by
  let g (i : V) (a : T) := if (i ∈ s ∧ a = t ↔ i ∈ Q) then p a else 0
  have hsum (i : V) : ∑ a, g i a =
      if i ∈ s then if i ∈ Q then p t else 1 - p t else 1 := by
    by_cases hi : i ∈ s
    · by_cases hj : i ∈ Q
      · simp [g,hi,hj]
      · simp only [g,hi,hj,true_and,iff_false,if_true,if_false]
        have h := sum_filter_add_sum_filter_not univ (fun a => a = t) p
        rw [sum_filter, sum_filter, hp, Fintype.sum_ite_eq'] at h
        linarith
    · have hj : i ∉ Q := fun h => hi (hQ h)
      simp [g,hi,hj,hp]
  calc
    _ = ∑ w : V → T, ∏ i, g i (w i) := by
      rw [sum_filter]
      apply sum_congr rfl
      intro w _
      have hw : mask s t w = Q ↔ ∀ i, (i ∈ s ∧ w i = t ↔ i ∈ Q) := by
        simp only [Finset.ext_iff,mask,mem_filter]
      simp only [g, Fintype.prod_ite_zero,hw]
    _ = ∏ i, ∑ a, g i a := (Fintype.prod_sum g).symm
    _ = _ := by
      simp only [hsum,prod_ite_mem,univ_inter]
      rw [prod_ite]
      have h₁ : s.filter (fun i => i ∈ Q) = Q := by
        ext i
        exact mem_filter.trans ⟨And.right, fun h => ⟨hQ h,h⟩⟩
      have h₂ : s.filter (fun i => i ∉ Q) = s \ Q := by ext; simp
      rw [h₁,h₂,prod_const,prod_const,Thinning.prob]

/-- Categorical choices at each vertex induce the Bernoulli law on every
individual mask, including when the slot set is a proper subset. -/
lemma categorical_marginal (p : T → ℝ) (hp : ∑ t, p t = 1) (t : T) (f : Finset V → ℝ) :
    Masks.avg (fun w : V → T => ∏ i, p (w i)) (fun w => f (mask s t w)) =
      Thinning.avg s (p t) f := by
  have hmap : ∀ w ∈ univ, mask s t w ∈ s.powerset :=
    fun _ _ => mem_powerset.mpr (filter_subset _ _)
  rw [Masks.avg, ← sum_fiberwise_of_maps_to hmap, Thinning.avg]
  apply sum_congr rfl
  intro Q hQ
  rw [← atom s p hp t (mem_powerset.mp hQ), sum_mul]
  exact sum_congr rfl fun w hw => by rw [(mem_filter.mp hw).2]

/-- `none` is the unused category, `some none` is the full mask, and the
remaining nine choices index the restricted masks. -/
abbrev Tag := Option (Option (Fin 9))

def tagProb (ρ : ℝ) : Tag → ℝ
  | none => 1/8 - 9*ρ
  | some none => 7/8
  | some (some _) => ρ

lemma tagProb_sum (ρ : ℝ) : ∑ t, tagProb ρ t = 1 := by
  simp [Tag,Fintype.sum_option,tagProb]
  ring

lemma tagProb_nonneg {ρ : ℝ} (hρ : 0 ≤ ρ) (hρ' : 9 * ρ ≤ 1/8) (t : Tag) :
    0 ≤ tagProb ρ t := by
  rcases t with _ | (_ | j)
  · exact sub_nonneg.mpr hρ'
  · norm_num [tagProb]
  · exact hρ

def tag (j : ℕ) : Tag := some (some ⟨j % 9,Nat.mod_lt _ (by decide)⟩)

/-- Entries 0 through 7 supply the eight summands of (36), and entry 8
is the denominator mask. No indices beyond this range are needed. -/
def categorical {ρ : ℝ} (hρ : 0 ≤ ρ) (hρ' : 9 * ρ ≤ 1/8) :
    Draw s ρ (V → Tag) where
  μ w := ∏ i, tagProb ρ (w i)
  Q := mask s (some none : Tag)
  R w j := mask s (tag j) w
  nonneg _ := prod_nonneg fun _ _ => tagProb_nonneg hρ hρ' _
  subset _ _ := filter_subset _ _
  full_marginal := categorical_marginal s (tagProb ρ) (tagProb_sum ρ) (some none)
  restricted_marginal j := categorical_marginal s (tagProb ρ) (tagProb_sum ρ) (tag j)

theorem categorical_disjoint {ρ : ℝ} (hρ : 0 ≤ ρ) (hρ' : 9 * ρ ≤ 1/8) (w : V → Tag) :
    (∀ j, Disjoint ((categorical s hρ hρ').Q w) ((categorical s hρ hρ').R w j)) ∧
    (∀ j < 9, ∀ k < 9, j ≠ k →
      Disjoint ((categorical s hρ hρ').R w j) ((categorical s hρ hρ').R w k)) := by
  constructor
  · intro j
    exact disjoint_mask s (show (some none : Tag) ≠ tag j by simp [tag]) w
  · intro j hj k hk hne
    apply disjoint_mask
    simp [tag,Fin.ext_iff,Nat.mod_eq_of_lt hj,Nat.mod_eq_of_lt hk,hne]

end Endpoint.JointReport
