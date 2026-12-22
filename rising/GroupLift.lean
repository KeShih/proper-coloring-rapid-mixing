import Mathlib

/-!
# A clique enforcing a forbidden group

For distinct visible endpoint colors, extensions are injections from the
auxiliary clique into the group with both colors removed. Activity credits
at the two endpoints cancel the dependence of this count on visible colors.
-/

open Finset
namespace Rising.Groups
noncomputable section

def extensions (P : Finset ℕ) (r a b : ℕ) : ℕ :=
  Fintype.card (Fin (r-1) ↪ ↥((P.erase a).erase b))

def credit (P : Finset ℕ) (r a : ℕ) : ℝ := if a ∈ P then (r : ℝ) else 1

theorem extension_count (P : Finset ℕ) {r a b : ℕ} (hr : 2 ≤ r)
    (hP : P.card = r) (hab : a ≠ b) :
    extensions P r a b =
      if a ∈ P ∧ b ∈ P then 0
      else if a ∈ P ∨ b ∈ P then (r-1).factorial else r.factorial := by
  rw [extensions, Fintype.card_embedding_eq, Fintype.card_coe, Fintype.card_fin]
  by_cases ha : a ∈ P
  · by_cases hb : b ∈ P
    · have hbe : b ∈ P.erase a := mem_erase.mpr ⟨hab.symm,hb⟩
      rw [if_pos ⟨ha,hb⟩, card_erase_of_mem hbe, card_erase_of_mem ha, hP]
      exact Nat.descFactorial_of_lt (by omega)
    · have hbe : b ∉ P.erase a := fun h => hb (mem_erase.mp h).2
      rw [if_neg (fun h => hb h.2), if_pos (Or.inl ha), erase_eq_of_notMem hbe,
        card_erase_of_mem ha, hP, Nat.descFactorial_self]
  · rw [erase_eq_of_notMem ha,if_neg (fun h => ha h.1)]
    by_cases hb : b ∈ P
    · rw [if_pos (Or.inr hb),card_erase_of_mem hb,hP,Nat.descFactorial_self]
    · rw [if_neg (not_or.mpr ⟨ha,hb⟩),erase_eq_of_notMem hb,hP]
      cases r with
      | zero => omega
      | succ r =>
        rw [Nat.succ_sub_one]
        cases r with
        | zero => omega
        | succ r =>
          rw [Nat.descFactorial_eq_div (by omega)]
          simp

theorem extension_cancel (P : Finset ℕ) {r a b : ℕ} (hr : 2 ≤ r)
    (hP : P.card = r) (hab : a ≠ b) :
    (extensions P r a b : ℝ) * (credit P r a * credit P r b) =
      if a ∈ P ∧ b ∈ P then (0:ℝ) else (r.factorial : ℝ) := by
  have hf : ((r-1).factorial : ℝ) * r = r.factorial := by
    cases r with
    | zero => omega
    | succ r => simp [Nat.factorial_succ, mul_comm]
  rw [extension_count P hr hP hab]
  by_cases ha : a ∈ P <;> by_cases hb : b ∈ P <;> simp [credit,ha,hb,hf]

variable {I V : Type*} [DecidableEq I] [DecidableEq V]

def activity (S : Finset I) (P : I → Finset ℕ) (r a : ℕ) :=
  (∏ i ∈ S, credit (P i) r a) / (r : ℝ)

omit [DecidableEq I] in
theorem activity_formula (S : Finset I) (P : I → Finset ℕ) {r : ℕ} (hr : 0 < r)
    (hd : Set.PairwiseDisjoint (S : Set I) P) (a : ℕ) :
    activity S P r a = if a ∈ S.biUnion P then (1:ℝ) else 1/r := by
  classical
  unfold activity
  by_cases ha : a ∈ S.biUnion P
  · rw [if_pos ha]
    obtain ⟨i,hi,hai⟩ := mem_biUnion.mp ha
    rw [prod_eq_single_of_mem i hi]
    · simp only [credit,if_pos hai]
      exact div_self (by positivity)
    · intro j hj hji
      have hn : a ∉ P j := fun h => disjoint_left.mp (hd hj hi hji) h hai
      simp [credit,hn]
  · rw [if_neg ha]
    rw [prod_eq_one]
    intro i hi
    have hn : a ∉ P i := fun h => ha (mem_biUnion.mpr ⟨i,hi,h⟩)
    simp [credit,hn]

omit [DecidableEq I] in
theorem activity_sum (S : Finset I) (P : I → Finset ℕ) {r q : ℕ} (hr : 0 < r)
    (hd : Set.PairwiseDisjoint (S : Set I) P) (hP : ∀ i ∈ S, (P i).card = r)
    (hq : ∀ i ∈ S, P i ⊆ range q) :
    ∑ a ∈ range q, activity S P r a = (q : ℝ)/r + (r-1 : ℝ) * S.card := by
  classical
  let U := S.biUnion P
  have hsub : U ⊆ range q := by
    intro a ha
    obtain ⟨i,hi,h⟩ := mem_biUnion.mp ha
    exact hq _ hi h
  have hcard : U.card = S.card * r := by
    unfold U
    rw [card_biUnion hd, sum_congr rfl hP, sum_const, smul_eq_mul]
  have hf : (range q).filter (fun a => a ∈ U) = U := by
    ext a
    exact mem_filter.trans ⟨fun h => h.2, fun h => ⟨hsub h,h⟩⟩
  have hform (a : ℕ) : activity S P r a =
      1/(r : ℝ) + (if a ∈ U then 1-1/(r : ℝ) else 0) := by
    rw [activity_formula S P hr hd]
    unfold U
    split <;> ring
  simp_rw [hform]
  rw [sum_add_distrib, ← sum_filter, hf, sum_const, sum_const, card_range, hcard]
  simp only [nsmul_eq_mul, Nat.cast_mul]
  have hr0 : (r : ℝ) ≠ 0 := by positivity
  field_simp

/-- Groups on the edges incident to one visible site. -/
def incidents (S : Finset I) (u v : I → V) (j : V) :=
  S.filter fun i => j ∈ ({u i,v i} : Finset V)

omit [DecidableEq I] in
theorem visible_weight [Fintype V] (S : Finset I) (u v : I → V) (P : I → Finset ℕ)
    {r : ℕ} (hr : 2 ≤ r) (hP : ∀ i ∈ S, (P i).card = r)
    (huv : ∀ i ∈ S, u i ≠ v i) (x : V → ℕ) (hx : ∀ i ∈ S, x (u i) ≠ x (v i)) :
    (∏ j, activity (incidents S u v j) P r (x j)) *
      (∏ i ∈ S, (extensions (P i) r (x (u i)) (x (v i)) : ℝ)) =
    if ∀ i ∈ S, ¬ (x (u i) ∈ P i ∧ x (v i) ∈ P i) then
      (r.factorial : ℝ)^S.card / (r : ℝ)^Fintype.card V else 0 := by
  classical
  let b := fun j i => if j ∈ ({u i,v i} : Finset V) then credit (P i) r (x j) else 1
  have hb : ∀ j, activity (incidents S u v j) P r (x j) =
      (∏ i ∈ S, b j i) / r := by
    intro j
    unfold activity incidents
    rw [prod_filter]
  have ht : ∀ i ∈ S, ∏ j, b j i =
      credit (P i) r (x (u i)) * credit (P i) r (x (v i)) := by
    intro i hi
    unfold b
    rw [← prod_filter]
    have id : univ.filter (fun j => j ∈ ({u i,v i} : Finset V)) = ({u i,v i} : Finset V) := by
      ext
      simp
    rw [id,prod_insert (by simp [huv i hi]),prod_singleton]
  simp_rw [hb]
  rw [prod_div_distrib, prod_const, card_univ, prod_comm, prod_congr rfl ht,
    div_mul_eq_mul_div, mul_comm _ (∏ i ∈ S, (extensions (P i) r (x (u i)) (x (v i)) : ℝ)),
    ← prod_mul_distrib]
  split_ifs with good
  · apply congrArg (· / (r : ℝ)^Fintype.card V)
    rw [← prod_const]
    exact prod_congr rfl fun i hi => (extension_cancel (P i) hr (hP i hi) (hx i hi)).trans
      (if_neg (good i hi))
  · push Not at good
    obtain ⟨i,hi,hbad⟩ := good
    have hzero := (extension_cancel (P i) hr (hP i hi) (hx i hi)).trans (if_pos hbad)
    rw [prod_eq_zero hi hzero,zero_div]

/-- At the two-center obstruction, a legal single-site move preserves both
group labels. -/
def step (x y : Bool × Bool) : Prop :=
  x.1 ≠ x.2 ∧ y.1 ≠ y.2 ∧ (x.1 = y.1 ∨ x.2 = y.2)

theorem endpoint_obstruction :
    ¬Relation.ReflTransGen step (false,true) (true,false) := by
  have inv {x y} (h : Relation.ReflTransGen step x y) : x = y := by
    induction h with
    | refl => rfl
    | @tail b c _ hs ih =>
      have same : ∀ b c, step b c → b = c := by unfold step; decide
      exact ih.trans (same b c hs)
  exact fun h => by have := inv h; contradiction

end
end Rising.Groups

