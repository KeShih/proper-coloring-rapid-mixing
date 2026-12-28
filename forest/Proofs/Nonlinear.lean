import Targets.Observations
import Proofs.NLLimit

/-! Proposition 7.2, pp. 22–24. The local observations, with a subfamily of the singletons
replaced by a separately 1-Lipschitz function, and the displayed product. -/
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace Forest.Solutions

/-- Change the coordinates one at a time inside the product of the ranges. -/
theorem lip_telescope {n q : ℕ} {A : ListModel n q} {U : Readings n q}
    {J : Finset (Fin U.m)} {Φ : U.Values J → ℝ} (hΦ : U.separateLip A J Φ)
    {v w : U.Values J} (hv : U.inRange A J v) (hw : U.inRange A J w) :
    |Φ v - Φ w| ≤ ∑ j : ↥J, |v j - w j| := by
  have key : ∀ T : Finset ↥J, |Φ (fun j => if j ∈ T then v j else w j) - Φ w| ≤
      ∑ j ∈ T, |v j - w j| := by
    intro T
    induction T using Finset.induction_on with
    | empty => simp
    | insert k T hk ih =>
      have hr : ∀ T : Finset ↥J, U.inRange A J fun j => if j ∈ T then v j else w j := by
        intro T j
        dsimp only
        split_ifs
        · exact hv j
        · exact hw j
      have h1 := hΦ _ _ (hr (insert k T)) (hr T) k fun l hl => by
        simp [Finset.mem_insert, hl]
      simp only [Finset.mem_insert_self, if_true, if_neg hk] at h1
      rw [Finset.sum_insert hk]
      exact (abs_sub_le _ _ _).trans (add_le_add h1 ih)
  have h := key Finset.univ
  simpa using h

theorem nonlinear_general : Forest.NonlinearGeneral := by
  intro n q A hA U hU J hJ Φ hΦ
  have key := NLT.general_case (ι := Fin U.m) hA U.S U.t U.u (fun j => (hU.1 j).2.1)
    (fun j => (hU.1 j).2.2.1) (fun i hi => by rw [Finset.sum_filter]; exact hU.2 i hi)
    (fun j => (hU.1 j).2.2.2) J hJ (fun x => Φ fun j => U.u j.val x) (fun x y hx hy => by
      refine (lip_telescope hΦ (fun j => ⟨x, hx, rfl⟩) (fun j => ⟨y, hy, rfl⟩)).trans
        (le_of_eq ?_)
      exact Finset.sum_coe_sort J fun j => |U.u j x - U.u j y|)
  exact key

/-- Multiplication is 1-Lipschitz in each coordinate of the unit cube. -/
theorem prod_lip {ι : Type} (S : Finset ι) (a b : ι → ℝ) (ha : ∀ i ∈ S, 0 ≤ a i ∧ a i ≤ 1)
    (hb : ∀ i ∈ S, 0 ≤ b i ∧ b i ≤ 1) :
    |∏ i ∈ S, a i - ∏ i ∈ S, b i| ≤ ∑ i ∈ S, |a i - b i| := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert k S hk ih =>
    rw [Finset.prod_insert hk, Finset.prod_insert hk, Finset.sum_insert hk]
    have ih := ih (fun i hi => ha i (Finset.mem_insert_of_mem hi))
      fun i hi => hb i (Finset.mem_insert_of_mem hi)
    have h1 := ha k (Finset.mem_insert_self _ _)
    have h2 : 0 ≤ ∏ i ∈ S, b i :=
      Finset.prod_nonneg fun i hi => (hb i (Finset.mem_insert_of_mem hi)).1
    have h3 : ∏ i ∈ S, b i ≤ 1 :=
      Finset.prod_le_one (fun i hi => (hb i (Finset.mem_insert_of_mem hi)).1)
        fun i hi => (hb i (Finset.mem_insert_of_mem hi)).2
    have e : a k * ∏ i ∈ S, a i - b k * ∏ i ∈ S, b i =
        a k * (∏ i ∈ S, a i - ∏ i ∈ S, b i) + (a k - b k) * ∏ i ∈ S, b i := by ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg h1.1, abs_of_nonneg h2, add_comm]
    refine add_le_add ?_ ?_
    · exact mul_le_of_le_one_right (abs_nonneg _) h3
    · exact (mul_le_of_le_one_left (abs_nonneg _) h1.2).trans ih

theorem nonlinear_product : Forest.NonlinearProduct := by
  intro n q A hA S hS g hg
  have hlist : ∀ x, 0 < A.weight x → ∀ i, x i ∈ A.palette i := fun x hx => by
    by_contra h
    exact hx.ne' (NLT.weight_off h)
  have key := NLT.general_case (ι := ↥S) hA (fun i => {i.val}) (fun i => A.spare i.val)
    (fun i x => g i.val (x i.val))
    (fun j i hi => by rw [Finset.mem_singleton.mp hi]; exact (hS _ j.property).1)
    (fun j => (hS _ j.property).2) ?_
    (fun j x y h => by rw [h j.val (Finset.mem_singleton_self _)])
    Finset.univ (fun j _ => Finset.card_singleton _)
    (fun x => ∏ i ∈ S, g i (x i)) (fun x y hx hy => ?_)
  · simp only [Finset.sdiff_self, Finset.sum_empty, add_zero, ListModel.price,
      Finset.card_singleton, if_true, Finset.sum_singleton] at key
    refine key.trans (le_of_eq ?_)
    exact Finset.sum_coe_sort S fun i =>
      A.activity i / A.spare i * var A.weight (fun x => g i (x i))
  · intro i hi
    rw [Finset.sum_filter]
    simp only [Finset.mem_singleton]
    rw [Finset.sum_coe_sort S fun j => if i = j then A.spare j else 0, Finset.sum_ite_eq]
    split_ifs
    · exact le_rfl
    · exact hA.2.2 i hi
  · rw [Finset.sum_coe_sort S fun i => |g i (x i) - g i (y i)|]
    exact prod_lip S _ _ (fun i hi => hg i hi _ (hlist x hx i)) fun i hi => hg i hi _ (hlist y hy i)

theorem nonlinear : Forest.Nonlinear := ⟨nonlinear_general, nonlinear_product⟩

end Forest.Solutions
