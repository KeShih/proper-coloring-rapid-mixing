import Proofs.PertHered
import Proofs.RRBase

/-! Hypotheses of Proposition C.1 with an explicit lower bound S on the spare
activities, and the variance bound for one-site functions of the perturbed law. -/
set_option autoImplicit false
noncomputable section
open scoped Classical
open Finset
namespace Forest.Pert

variable {n q : ℕ}

structure Good (A : ListModel n q) (B : Perturb n q) (S ζ η : ℝ) : Prop where
  data : A.data
  val : B.valid
  spos : 0 < S
  zpos : 0 < ζ
  npos : 0 < η
  nlt : η < 1
  gap : ∀ i, S ≤ A.activity i - robustDegree A B i
  deg : ∀ i, ζ * robustDegree A B i ≤ S
  edge : ∀ i j, A.G.Adj i j → 1 - A.β i j ≤ (1 - η) * max 1 S

/-- The number of colors seen by a factor. -/
def qF (A : ListModel n q) (B : Perturb n q) (l : Fin B.m) : ℝ := A.unionSize (B.scope l)

theorem activity_le {A : ListModel n q} (hA : A.data) {F : Finset (Fin n)} {i : Fin n}
    (hi : i ∈ F) : A.activity i ≤ A.unionSize F := by
  unfold ListModel.activity
  refine (sum_le_sum fun a ha => ((hA.1 i).2 a ha).2).trans ?_
  rw [sum_const, nsmul_eq_mul, mul_one]
  exact_mod_cast card_le_card fun a ha => mem_biUnion.mpr ⟨i, hi, ha⟩

theorem effective_nn {A : ListModel n q} (hA : A.data) (i : Fin n) : 0 ≤ A.effective i :=
  sum_nonneg fun j hj => sub_nonneg.mpr (hA.2 i j (mem_filter.mp hj).2).2.2

namespace Good
variable {A : ListModel n q} {B : Perturb n q} {S ζ η : ℝ} (h : Good A B S ζ η)
include h

omit h in
theorem qF_nn (l : Fin B.m) : 0 ≤ qF A B l := Nat.cast_nonneg _

theorem load_nn (i : Fin n) (l : Fin B.m) : 0 ≤ if i ∈ B.scope l then
    ((B.scope l).card : ℝ) * A.unionSize (B.scope l) * B.α l else 0 := by
  split_ifs
  · exact mul_nonneg (by positivity) (h.val l).2.1
  · exact le_rfl

theorem deg_nn (i : Fin n) : 0 ≤ robustDegree A B i :=
  add_nonneg (effective_nn h.data i) (sum_nonneg fun l _ => h.load_nn i l)

theorem act_pos (i : Fin n) : 0 < A.activity i := by
  linarith [h.gap i, h.deg_nn i, h.spos]

theorem s_le (i : Fin n) : S ≤ A.activity i := by linarith [h.gap i, h.deg_nn i]

theorem deg_le (i : Fin n) : robustDegree A B i ≤ S / ζ := by
  rw [le_div_iff₀' h.zpos]; exact h.deg i

theorem qF_pos (l : Fin B.m) : 0 < qF A B l := by
  obtain ⟨i, hi⟩ : (B.scope l).Nonempty := card_pos.mp (by have := (h.val l).1; omega)
  exact (h.act_pos i).trans_le (activity_le h.data hi)

theorem weight_nn (x : Coloring n q) : 0 ≤ B.tilt A.weight x :=
  mul_nonneg (Pert.weight_nn h.data x)
    (prod_nonneg fun l _ => by linarith [((h.val l).2.2.2.1 x).1, (h.val l).2.2.1])

theorem R_pos (l : Fin B.m) (x : Coloring n q) : 0 < B.R l x := by
  linarith [((h.val l).2.2.2.1 x).1, (h.val l).2.2.1]

/-- Room for slightly larger capacities of the factors. -/
theorem exists_room : ∃ τ : ℝ, 0 < τ ∧ (∀ l, B.α l + τ < 1) ∧
    ∀ i, (∑ l, if i ∈ B.scope l then ((B.scope l).card : ℝ) * qF A B l * τ else 0) ≤ S/2 := by
  set P := ∑ l, ((B.scope l).card : ℝ) * qF A B l with hP
  have hP0 : 0 ≤ P := sum_nonneg fun l _ => mul_nonneg (Nat.cast_nonneg _) (qF_nn l)
  have h1 : ∀ l, ∀ᶠ τ in nhdsWithin (0:ℝ) (Set.Ioi 0), B.α l + τ < 1 := fun l => by
    filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr (h.val l).2.2.1)] with τ hτ
    linarith [hτ.2]
  have h2 : ∀ᶠ τ in nhdsWithin (0:ℝ) (Set.Ioi 0), τ < S/(2*(P+1)) := by
    filter_upwards [Ioo_mem_nhdsGT (div_pos h.spos (by linarith : 0 < 2*(P+1)))] with τ hτ
    exact hτ.2
  obtain ⟨τ, ⟨g1, g2⟩, g3⟩ :=
    ((Filter.eventually_all.mpr h1).and h2 |>.and self_mem_nhdsWithin).exists
  have hτ : 0 < τ := g3
  refine ⟨τ, hτ, g1, fun i => ?_⟩
  have h4 : (∑ l, if i ∈ B.scope l then ((B.scope l).card : ℝ) * qF A B l * τ else 0) ≤ P * τ := by
    rw [hP, sum_mul]
    refine sum_le_sum fun l _ => ?_
    have := mul_nonneg (mul_nonneg (Nat.cast_nonneg (α := ℝ) (B.scope l).card) (qF_nn (A := A) (B := B) l)) hτ.le
    split_ifs
    · exact le_rfl
    · exact this
  rw [lt_div_iff₀ (by linarith)] at g2
  nlinarith

/-- Conditional variance bound for sums of one-site functions. -/
theorem visible (hNL : Forest.NonlinearGeneral) (U : Finset (Fin n)) {x : Coloring n q}
    (hx : 0 < A.weight x) (u : Fin n → Fin q → ℝ) :
    vr (pin (B.tilt A.weight) U x) (fun y => ∑ i, u i (y i)) ≤
      ∑ i, 2 * (1 + 1/ζ) * vr (pin (B.tilt A.weight) U x) (fun y => u i (y i)) := by
  obtain ⟨τ, hτ, hτ1, hτ2⟩ := h.exists_room
  let T : Fin n ⊕ Fin B.m → Finset (Fin n) := Sum.elim (fun i => {i}) B.scope
  let tF : Fin B.m → ℝ := fun l => ((B.scope l).card : ℝ) * qF A B l * (B.α l + τ)
  let tS : Fin n → ℝ := fun i => A.spare i - ∑ l, if i ∈ B.scope l then tF l else 0
  let t : Fin n ⊕ Fin B.m → ℝ := Sum.elim tS tF
  let c : Fin n ⊕ Fin B.m → ℝ :=
    Sum.elim A.activity (fun l => ((B.scope l).card : ℝ) * qF A B l)
  have hcF : ∀ l, 0 < ((B.scope l).card : ℝ) * qF A B l := fun l =>
    mul_pos (Nat.cast_pos.mpr (by have := (h.val l).1; omega)) (h.qF_pos l)
  have hαn : ∀ l, 0 < B.α l + τ := fun l => add_pos_of_nonneg_of_pos (h.val l).2.1 hτ
  have htF : ∀ l, 0 < tF l := fun l => mul_pos (hcF l) (hαn l)
  have htS : ∀ i, (A.activity i - robustDegree A B i) / 2 ≤ tS i := by
    intro i
    have e : ∑ l, (if i ∈ B.scope l then tF l else 0) =
        (robustDegree A B i - A.effective i) +
          ∑ l, if i ∈ B.scope l then ((B.scope l).card : ℝ) * qF A B l * τ else 0 := by
      rw [robustDegree, add_sub_cancel_left, ← sum_add_distrib]
      refine sum_congr rfl fun l _ => ?_
      split_ifs
      · simp only [tF, qF]; ring
      · ring
    simp only [tS, e, ListModel.spare]
    linarith [hτ2 i, h.gap i]
  have htS0 : ∀ i, 0 < tS i := fun i => by linarith [htS i, h.gap i, h.spos]
  have ht : ∀ j, 0 < t j := by
    rintro (i | l)
    · exact htS0 i
    · exact htF l
  have hc0 : ∀ j, 0 ≤ c j := by
    rintro (i | l)
    · exact (h.act_pos i).le
    · exact (hcF l).le
  have hK : ∀ j, 0 ≤ c j / t j := fun j => div_nonneg (hc0 j) (ht j).le
  have h0 : Cost A.weight A.weight T (fun j => c j / t j) ∅ := by
    intro V y hy v hv _
    refine base hNL h.data T t c v ht (fun i => ?_) hc0 ?_ ?_ hv V hy
    · rw [Fintype.sum_sum_type]
      have : ∑ j, (if i ∈ T (Sum.inl j) then t (Sum.inl j) else 0) = tS i := by
        simp [T, t]
      rw [this]
      exact (sub_add_cancel (A.spare i) (∑ l, if i ∈ B.scope l then tF l else 0)).le
    · rintro (i | l) j hj
      · rw [show j = i from mem_singleton.mp hj]; exact le_rfl
      · refine (activity_le h.data hj).trans ?_
        refine le_mul_of_one_le_left (qF_nn l) ?_
        exact_mod_cast (by have := (h.val l).1; omega : 1 ≤ (B.scope l).card)
    · rintro (i | l) hj
      · simp [T] at hj
      · exact le_rfl
  let R : Fin n ⊕ Fin B.m → Weight n q := Sum.elim (fun _ _ => 1) B.R
  let α : Fin n ⊕ Fin B.m → ℝ := Sum.elim (fun _ => 0) B.α
  let s : Finset (Fin n ⊕ Fin B.m) := univ.map ⟨Sum.inr, Sum.inr_injective⟩
  have hs : ∀ j ∈ s, α j < 1 ∧ 1 < c j / t j ∧ α j * (c j / t j) ≤ 1 ∧
      (∀ x, 1 - α j ≤ R j x ∧ R j x ≤ 1) ∧ ∀ x y, (∀ i ∈ T j, x i = y i) → R j x = R j y := by
    intro j hj
    obtain ⟨l, -, rfl⟩ := mem_map.mp hj
    have e : c (Sum.inr l) / t (Sum.inr l) = 1 / (B.α l + τ) := by
      simp only [c, t, tF, Sum.elim_inr]
      rw [div_mul_eq_div_div, div_self (hcF l).ne']
    obtain ⟨-, -, v3, v4, v5⟩ := h.val l
    refine ⟨v3, ?_, ?_, v4, v5⟩
    · change 1 < c (Sum.inr l) / t (Sum.inr l)
      rw [e, lt_div_iff₀ (hαn l), one_mul]; exact hτ1 l
    · change B.α l * (c (Sum.inr l) / t (Sum.inr l)) ≤ 1
      rw [e, mul_one_div, div_le_one (hαn l)]; linarith
  obtain ⟨-, key⟩ := cost_all (Pert.weight_nn h.data) hK h0 s hs
  have hW : (fun x => (∏ j ∈ s, R j x) * A.weight x) = B.tilt A.weight := by
    funext y
    simp only [s, R, prod_map, Function.Embedding.coeFn_mk, Sum.elim_inr, Perturb.tilt, mul_comm]
  rw [hW] at key
  let v : Fin n ⊕ Fin B.m → Weight n q := Sum.elim (fun i y => u i (y i)) (fun _ => 0)
  have hv : Loc T v := by
    rintro (i | l) y z hyz
    · change u i (y i) = u i (z i)
      rw [hyz i (mem_singleton_self i)]
    · rfl
  have h3 := key U x hx v hv fun j hj => by
    obtain ⟨l, -, rfl⟩ := mem_map.mp hj; rfl
  have hpn : ∀ y, 0 ≤ pin (B.tilt A.weight) U x y := pin_nn h.weight_nn U x
  rw [Fintype.sum_sum_type] at h3
  simp only [Fintype.sum_sum_type, v, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply,
    sum_const_zero, add_zero] at h3
  have h4 : vr (pin (B.tilt A.weight) U x) (0 : Weight n q) = 0 := vr_const hpn 0
  simp only [h4, mul_zero, sum_const_zero, add_zero] at h3
  refine h3.trans (sum_le_sum fun i _ => mul_le_mul_of_nonneg_right ?_ (vr_nn hpn _))
  change A.activity i / tS i ≤ _
  rw [div_le_iff₀ (htS0 i)]
  have h5 := h.deg_le i
  have h6 := h.gap i
  have h7 : A.activity i ≤ (1 + 1/ζ) * (A.activity i - robustDegree A B i) := by
    have : S * (1/ζ) ≤ (A.activity i - robustDegree A B i) * (1/ζ) :=
      mul_le_mul_of_nonneg_right h6 (one_div_nonneg.mpr h.zpos.le)
    rw [mul_one_div] at this
    linarith
  have h8 : 0 < 1 + 1/ζ := by have := one_div_pos.mpr h.zpos; linarith
  nlinarith [mul_le_mul_of_nonneg_left (htS i) h8.le]

end Good
end Forest.Pert
