import Proofs.PertGood

/-! The law of one color given all others, for a weighted list Potts law with
perturbations. -/
set_option autoImplicit false
noncomputable section
open scoped Classical
open Finset Function
namespace Forest.Pert

open Forest.RR

variable {n q : ℕ}

/-- Activities, zero off the palette. -/
def ga (A : ListModel n q) (i : Fin n) (a : Fin q) : ℝ := if a ∈ A.palette i then A.h i a else 0

/-- Edge penalties, zero off the graph. -/
def pp (A : ListModel n q) (i j : Fin n) : ℝ := if A.G.Adj i j then 1 - A.β i j else 0

/-- Edge factors at i toward the sites of T. -/
def Ed (A : ListModel n q) (T : Finset (Fin n)) (i : Fin n) (z : Coloring n q) (a : Fin q) : ℝ :=
  ∏ j ∈ T, (1 - if z j = a then pp A i j else 0)

/-- Perturbation factors at i. -/
def Rp (B : Perturb n q) (i : Fin n) (z : Coloring n q) (a : Fin q) : ℝ :=
  ∏ l, if i ∈ B.scope l then B.R l (update z i a) else 1

def Phi (A : ListModel n q) (B : Perturb n q) (i : Fin n) (z : Coloring n q) (a : Fin q) : ℝ :=
  Ed A univ i z a * Rp B i z a

def Nm (A : ListModel n q) (B : Perturb n q) (i : Fin n) (z : Coloring n q) : ℝ :=
  ∑ a, ga A i a * Phi A B i z a

theorem pp_self (A : ListModel n q) (i : Fin n) : pp A i i = 0 := if_neg (A.G.loopless.irrefl i)

theorem Ed_update (A : ListModel n q) (T : Finset (Fin n)) (i : Fin n) (z : Coloring n q)
    (a b : Fin q) : Ed A T i (update z i b) a = Ed A T i z a := by
  refine prod_congr rfl fun j _ => ?_
  by_cases hj : j = i
  · subst hj; simp [pp_self]
  · rw [update_of_ne hj]

theorem Rp_update (B : Perturb n q) (i : Fin n) (z : Coloring n q) (a b : Fin q) :
    Rp B i (update z i b) a = Rp B i z a := by
  unfold Rp; simp only [update_idem]

theorem Phi_update (A : ListModel n q) (B : Perturb n q) (i : Fin n) (z : Coloring n q)
    (a b : Fin q) : Phi A B i (update z i b) a = Phi A B i z a := by
  unfold Phi; rw [Ed_update, Rp_update]

theorem Nm_update (A : ListModel n q) (B : Perturb n q) (i : Fin n) (z : Coloring n q)
    (b : Fin q) : Nm A B i (update z i b) = Nm A B i z := by
  unfold Nm; simp only [Phi_update]

/-- The product of the edge factors at i, after giving i the color a. -/
theorem edge_split {A : ListModel n q} (hA : A.data) (i : Fin n) (z : Coloring n q) (a : Fin q) :
    ∏ e ∈ (edges A.G).filter (fun e => e.1 = i ∨ e.2 = i),
      (if update z i a e.1 = update z i a e.2 then A.β e.1 e.2 else 1) = Ed A univ i z a := by
  have h1 : Ed A univ i z a = ∏ j ∈ nbr A.G i, (if z j = a then A.β i j else 1) := by
    symm
    unfold Ed
    refine prod_subset_one_on_sdiff (subset_univ _) (fun j hj => ?_) (fun j hj => ?_)
    · have : ¬ A.G.Adj i j := fun h => (mem_sdiff.mp hj).2 (by simp [nbr, h])
      simp [pp, this]
    · have : A.G.Adj i j := (mem_filter.mp hj).2
      simp only [pp, this, if_true]
      split_ifs <;> ring
  rw [h1]
  refine prod_nbij' (fun e => if e.1 = i then e.2 else e.1)
    (fun j => if i < j then (i,j) else (j,i)) ?_ ?_ ?_ ?_ ?_
  · intro e he
    obtain ⟨he1, he2⟩ := mem_filter.mp he
    simp only [edges, mem_filter, mem_univ, true_and] at he1
    simp only [nbr, mem_filter, mem_univ, true_and]
    split_ifs with h
    · exact h ▸ he1.2
    · exact (he2.resolve_left h) ▸ he1.2.symm
  · intro j hj
    have hj : A.G.Adj i j := (mem_filter.mp hj).2
    split_ifs with h
    · simp [edges, h, hj]
    · simp [edges, lt_of_le_of_ne (not_lt.mp h) hj.ne', hj.symm]
  · intro e he
    obtain ⟨he1, he2⟩ := mem_filter.mp he
    simp only [edges, mem_filter, mem_univ, true_and] at he1
    by_cases h : e.1 = i
    · simp only [h, if_true]
      rw [if_pos (h ▸ he1.1), ← h]
    · have h2 := he2.resolve_left h
      simp only [h, if_false]
      rw [if_neg (h2 ▸ not_lt.mpr he1.1.le), ← h2]
  · intro j hj
    have hj : A.G.Adj i j := (mem_filter.mp hj).2
    by_cases h : i < j
    · simp [h]
    · simp [h, hj.ne']
  · intro e he
    obtain ⟨he1, he2⟩ := mem_filter.mp he
    simp only [edges, mem_filter, mem_univ, true_and] at he1
    by_cases h : e.1 = i
    · have h2 : e.2 ≠ i := fun hc => he1.2.ne (h.trans hc.symm)
      simp only [h, if_true, update_self, update_of_ne h2, eq_comm (a := a)]
    · have h2 := he2.resolve_left h
      simp only [h, if_false, h2, update_self, update_of_ne h]
      rw [(hA.2 _ _ (h2 ▸ he1.2)).1]

/-- The part of the weight that does not read the color at i. -/
def rest (A : ListModel n q) (B : Perturb n q) (i : Fin n) (z : Coloring n q) : ℝ :=
  (∏ k ∈ univ.erase i, ga A k (z k)) *
    (∏ e ∈ (edges A.G).filter (fun e => ¬ (e.1 = i ∨ e.2 = i)),
      if z e.1 = z e.2 then A.β e.1 e.2 else 1) *
    ∏ l, if i ∈ B.scope l then 1 else B.R l z

theorem factor {A : ListModel n q} (hA : A.data) {B : Perturb n q} (hB : B.valid) (i : Fin n)
    (z : Coloring n q) (a : Fin q) :
    B.tilt A.weight (update z i a) = rest A B i z * (ga A i a * Phi A B i z a) := by
  unfold Perturb.tilt ListModel.weight
  have h1 : ∏ k, (if update z i a k ∈ A.palette k then A.h k (update z i a k) else 0) =
      ga A i a * ∏ k ∈ univ.erase i, ga A k (z k) := by
    rw [← mul_prod_erase univ _ (mem_univ i)]
    congr 1
    · simp [ga]
    · refine prod_congr rfl fun k hk => ?_
      rw [update_of_ne (ne_of_mem_erase hk)]; rfl
  have h2 : ∏ e ∈ edges A.G, (if update z i a e.1 = update z i a e.2 then A.β e.1 e.2 else 1) =
      Ed A univ i z a * ∏ e ∈ (edges A.G).filter (fun e => ¬ (e.1 = i ∨ e.2 = i)),
        if z e.1 = z e.2 then A.β e.1 e.2 else 1 := by
    rw [← edge_split hA, ← prod_filter_mul_prod_filter_not (edges A.G)
      (fun e => e.1 = i ∨ e.2 = i)]
    congr 1
    refine prod_congr rfl fun e he => ?_
    have := (mem_filter.mp he).2
    push Not at this
    rw [update_of_ne this.1, update_of_ne this.2]
  have h3 : ∏ l, B.R l (update z i a) =
      Rp B i z a * ∏ l, if i ∈ B.scope l then 1 else B.R l z := by
    unfold Rp
    rw [← prod_mul_distrib]
    refine prod_congr rfl fun l _ => ?_
    split_ifs with hi
    · rw [mul_one]
    · rw [one_mul]
      exact (hB l).2.2.2.2 _ _ fun k hk =>
        update_of_ne (fun hc => hi (by rw [← hc]; exact hk)) _ _
  rw [h1, h2, h3]
  unfold rest Phi
  ring

theorem fiber_sum (W : Weight n q) (i : Fin n) (y : Coloring n q) :
    (∑ z, if agreeOff {i} y z then W z else 0) = ∑ b, W (update y i b) := by
  rw [← sum_filter]
  refine sum_nbij' (fun z => z i) (fun b => update y i b) ?_ ?_ ?_ ?_ ?_
  · intro _ _; exact mem_univ _
  · intro b _
    simpa using agree_update (mem_singleton_self i) y b
  · intro z hz
    have hz' : agreeOff {i} y z := (mem_filter.mp hz).2
    funext k
    by_cases hk : k = i
    · subst hk; simp
    · simp [hk, hz' k (by simpa using hk)]
  · intro b _; simp
  · intro z hz
    have hz' : agreeOff {i} y z := (mem_filter.mp hz).2
    congr 1
    funext k
    by_cases hk : k = i
    · subst hk; simp
    · simp [hk, hz' k (by simpa using hk)]

theorem cnd_eq {A : ListModel n q} (hA : A.data) {B : Perturb n q} (hB : B.valid) (i : Fin n)
    {y : Coloring n q} (hy : 0 < B.tilt A.weight y) (a : Fin q) :
    cnd (B.tilt A.weight) i y a = ga A i a * Phi A B i y a / Nm A B i y := by
  have hr : rest A B i y ≠ 0 := by
    intro hc
    have := factor hA hB i y (y i)
    rw [update_eq_self, hc, zero_mul] at this
    exact hy.ne' this
  unfold cnd redraw
  rw [if_pos (agree_update (mem_singleton_self i) y a), fiber_sum]
  simp only [factor hA hB]
  rw [← mul_sum, mul_div_mul_left _ _ hr]
  rfl

end Forest.Pert
