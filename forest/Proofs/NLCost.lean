import Proofs.NLUnique

/-! Proposition 7.2, the cost of one observation: positions read alone by a pair. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
open Finset ColoringFiveQuarters Potts Potts.CubeCalc Potts.EdgeProj

namespace NL
noncomputable section

/-- A sum over ordered pairs in a square, against both orientations. -/
theorem half_sum (T : Finset ℕ) (M : ℕ → ℕ → ℝ) (hs : ∀ a b, M a b = M b a)
    (h0 : ∀ a ∈ T, ∀ b ∈ T, 0 ≤ M a b) (P : Finset (ℕ × ℕ)) (hP : ∀ p ∈ P, p.1 < p.2) :
    2 * ∑ p ∈ P, (if p.1 ∈ T ∧ p.2 ∈ T then M p.1 p.2 else 0) ≤
      ∑ a ∈ T, ∑ b ∈ T, M a b := by
  rw [← sum_product', ← sum_filter]
  have h1 : ∑ p ∈ P with p.1 ∈ T ∧ p.2 ∈ T, M p.1 p.2 ≤
      ∑ p ∈ T ×ˢ T with p.1 < p.2, M p.1 p.2 := by
    refine sum_le_sum_of_subset_of_nonneg ?_ ?_
    · intro p hp
      obtain ⟨hp, h⟩ := mem_filter.mp hp
      exact mem_filter.mpr ⟨mem_product.mpr h, hP p hp⟩
    · intro p hp _
      obtain ⟨hp, -⟩ := mem_filter.mp hp
      obtain ⟨h1, h2⟩ := mem_product.mp hp
      exact h0 _ h1 _ h2
  have h2 : ∑ p ∈ T ×ˢ T with p.1 < p.2, M p.1 p.2 = ∑ p ∈ T ×ˢ T with p.2 < p.1, M p.1 p.2 := by
    refine sum_nbij' Prod.swap Prod.swap ?_ ?_ (fun _ _ => rfl) (fun _ _ => rfl)
      (fun p _ => hs _ _)
    · intro p hp
      simp only [mem_filter, mem_product, Prod.fst_swap, Prod.snd_swap] at hp ⊢
      tauto
    · intro p hp
      simp only [mem_filter, mem_product, Prod.fst_swap, Prod.snd_swap] at hp ⊢
      tauto
  have h3 : ∑ p ∈ T ×ˢ T with p.1 < p.2, M p.1 p.2 + ∑ p ∈ T ×ˢ T with p.2 < p.1, M p.1 p.2 ≤
      ∑ p ∈ T ×ˢ T, M p.1 p.2 := by
    rw [← sum_union]
    · refine sum_le_sum_of_subset_of_nonneg ?_ ?_
      · exact union_subset (filter_subset _ _) (filter_subset _ _)
      · intro p hp _
        obtain ⟨h1, h2⟩ := mem_product.mp hp
        exact h0 _ h1 _ h2
    · rw [disjoint_filter]
      intro p _ h
      omega
  linarith

variable {V : Type*} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj] {β : Sym2 V → ℝ} {A : V → Finset ℕ} {q : ℕ}
  {S : Finset V} {i : V} {u : (V → ℕ) → ℝ} {h : ℕ → ℝ}

variable (G β A S i) in
/-- Unnormalized joint law of the observed labels. -/
def marg (z : V → ℕ) (c : ℕ) : ℝ :=
  ∑ x ∈ Fintype.piFinset A, pw G β A x * if key S i x = z ∧ x i = c then 1 else 0

theorem marg_nonneg (hβ : ∀ e ∈ G.edgeFinset, 0 ≤ β e ∧ β e ≤ 1) (z : V → ℕ) (c : ℕ) :
    0 ≤ marg G β A S i z c :=
  sum_nonneg fun x _ => mul_nonneg (pw_nonneg G β A (fun e he => (hβ e he).1) x)
    (by split_ifs <;> norm_num)

/-- The unused list entry must have survived. -/
theorem tally_le (hA : ∀ v, A v ⊆ range q) (hβ : ∀ e ∈ G.edgeFinset, 0 ≤ β e ∧ β e ≤ 1)
    (leaf : ∀ c ∈ A i, ∃ v, G.Adj i v ∧ A v = {c} ∧ β s(i, v) = h c)
    {a b : ℕ} (hab : a ≠ b) (hb : b ∈ A i) (z : V → ℕ) :
    avg G β (fun R => tally (hard R) A S i z a b a) ≤ marg G β A S i z a * h b := by
  obtain ⟨v, hv, hAv, hβv⟩ := leaf b hb
  have he : s(i, v) ∈ G.edgeFinset := by
    rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]; exact hv
  let f : (V → ℕ) → ℝ := fun x => if key S i x = z ∧ x i = a then 1 else 0
  have hf : ∀ x ∈ Fintype.piFinset A, s(i, v) ∈ mono G x → f x = 0 := by
    intro x hx hm
    have h1 : x i = x v := by simpa [mono] using (mem_filter.mp hm).2
    have h2 : x v = b := by
      have := Fintype.mem_piFinset.mp hx v
      rwa [hAv, mem_singleton] at this
    exact if_neg fun h' => hab (by rw [← h'.2, h1, h2])
  have key' := avg_soft (β := β) hA he f hf
  rw [hβv, mul_comm] at key'
  refine le_trans (avg_mono hβ fun R _ => ?_) (le_of_eq key')
  refine sum_le_sum fun x hx => ?_
  by_cases hc : key S i x = z ∧ x i = a ∧ act (hard R) A i a b x
  · rw [if_pos hc, if_pos]
    · exact le_of_eq (if_pos ⟨hc.1, hc.2.1⟩).symm
    · intro heR
      obtain ⟨D, hD, hi⟩ := hc.2.2
      have hact := active_of_mem hD
      have h2 : x v = b := by
        have := ((mem_Ω_iff _ _ _).mp hx).1 v
        rwa [hAv, mem_singleton] at this
      have hvD : v ∈ D := hact.2.2.2 i hi v (hard_adj.mpr ⟨heR, hv.ne⟩) (Or.inr h2)
      have h3 := (hact.2.2.1 v hvD).2.1
      rw [hAv, mem_singleton] at h3
      exact hab h3
  · rw [if_neg hc]
    have hf0 : 0 ≤ f x := by simp only [f]; split_ifs <;> norm_num
    split_ifs <;> first | exact hf0 | exact le_rfl

/-- One pair of colors, averaged over the hard edges. -/
theorem unique_pair (hA : ∀ v, A v ⊆ range q) (hβ : ∀ e ∈ G.edgeFinset, 0 ≤ β e ∧ β e ≤ 1)
    (leaf : ∀ c ∈ A i, ∃ v, G.Adj i v ∧ A v = {c} ∧ β s(i, v) = h c)
    (hu : LocalTo S u) {a b : ℕ} (hab : a ≠ b) :
    2 * avg G β (fun R => ∑ x ∈ Ω (hard R) A,
        if pos S x a b = {i} then cv (hard R) A u x a b else 0) ≤
      ∑ z ∈ (Fintype.piFinset A).image (key S i),
        (if a ∈ room A S i z ∧ b ∈ room A S i z then
          min (marg G β A S i z a * h b) (marg G β A S i z b * h a) *
            (u (Function.update z i a) - u (Function.update z i b)) ^ 2 else 0) := by
  rw [← avg_mul]
  refine (avg_mono hβ fun R _ => unique_instance (H := hard R) (A := A) hu hab
    (Z := (Fintype.piFinset A).image (key S i))
    fun x hx => mem_image_of_mem _ (mem_filter.mp hx).1).trans ?_
  rw [avg_sum]
  refine sum_le_sum fun z _ => ?_
  by_cases hr : a ∈ room A S i z ∧ b ∈ room A S i z
  swap
  · simp only [if_neg hr]
    exact le_of_eq (by simp [avg])
  simp only [if_pos hr]
  rw [avg_mul, mul_comm]
  refine mul_le_mul_of_nonneg_right (le_min ?_ ?_) (sq_nonneg _)
  · exact tally_le hA hβ leaf hab (mem_filter.mp hr.2).1 z
  · have hz : ∀ j ∈ S, j ≠ i → z j ≠ a ∧ z j ≠ b := fun j hj hji =>
      ⟨(mem_filter.mp hr.1).2 j hj hji, (mem_filter.mp hr.2).2 j hj hji⟩
    rw [avg_congr fun R _ => (tally_swap (H := hard R) (A := A) hz).trans (tally_comm z b)]
    exact tally_le hA hβ leaf hab.symm (mem_filter.mp hr.1).1 z

/-- All pairs of colors read only at `i`. -/
theorem unique_cost (hA : ∀ v, A v ⊆ range q) (hβ : ∀ e ∈ G.edgeFinset, 0 ≤ β e ∧ β e ≤ 1)
    (hh : ∀ c ∈ A i, 0 < h c)
    (leaf : ∀ c ∈ A i, ∃ v, G.Adj i v ∧ A v = {c} ∧ β s(i, v) = h c)
    (hu : LocalTo S u) :
    2 * avg G β (fun R => ∑ x ∈ Ω (hard R) A, ∑ p ∈ pairs A,
        if pos S x p.1 p.2 = {i} then cv (hard R) A u x p.1 p.2 else 0) ≤
      ∑ x ∈ Fintype.piFinset A, pw G β A x *
        ((if x i ∈ room A S i x then ∑ c ∈ room A S i x, h c else 0) * u x ^ 2) := by
  set Z := (Fintype.piFinset A).image (key S i)
  let M : (V → ℕ) → ℕ → ℕ → ℝ := fun z a b =>
    min (marg G β A S i z a * h b) (marg G β A S i z b * h a) *
      (u (Function.update z i a) - u (Function.update z i b)) ^ 2
  have hroom : ∀ z, ∀ c ∈ room A S i z, 0 < h c := fun z c hc => hh c (mem_filter.mp hc).1
  have h1 : 2 * avg G β (fun R => ∑ x ∈ Ω (hard R) A, ∑ p ∈ pairs A,
      if pos S x p.1 p.2 = {i} then cv (hard R) A u x p.1 p.2 else 0) ≤
      ∑ p ∈ pairs A, ∑ z ∈ Z,
        if p.1 ∈ room A S i z ∧ p.2 ∈ room A S i z then M z p.1 p.2 else 0 := by
    rw [avg_congr fun R _ => sum_comm, avg_sum, mul_sum]
    exact sum_le_sum fun p hp => unique_pair hA hβ leaf hu (mem_filter.mp hp).2.ne
  have h2 : ∀ z, ∑ p ∈ pairs A, (if p.1 ∈ room A S i z ∧ p.2 ∈ room A S i z
      then M z p.1 p.2 else 0) ≤ (∑ c ∈ room A S i z, h c) *
        ∑ a ∈ room A S i z, marg G β A S i z a * u (Function.update z i a) ^ 2 := by
    intro z
    have a1 := half_sum (room A S i z) (M z)
      (fun a b => by simp only [M]; rw [min_comm]; ring)
      (fun a ha b hb => mul_nonneg (le_min
        (mul_nonneg (marg_nonneg hβ z a) (hroom z b hb).le)
        (mul_nonneg (marg_nonneg hβ z b) (hroom z a ha).le)) (sq_nonneg _))
      (pairs A) (fun p hp => (mem_filter.mp hp).2)
    have a2 := layer (room A S i z) (marg G β A S i z) h (fun a => u (Function.update z i a))
      (fun a _ => marg_nonneg hβ z a) (hroom z)
    linarith
  refine h1.trans ?_
  rw [sum_comm]
  refine (sum_le_sum fun z _ => h2 z).trans (le_of_eq ?_)
  simp only [marg, sum_mul, mul_sum]
  calc _ = ∑ x ∈ Fintype.piFinset A, ∑ z ∈ Z, ∑ a ∈ room A S i z,
        (∑ c ∈ room A S i z, h c) * (pw G β A x * (if key S i x = z ∧ x i = a then 1 else 0) *
          u (Function.update z i a) ^ 2) := by
        rw [sum_comm]
        refine sum_congr rfl fun z _ => ?_
        rw [sum_comm]
        simp only [sum_mul]
    _ = _ := by
        refine sum_congr rfl fun x hx => ?_
        have hkZ : key S i x ∈ Z := mem_image_of_mem _ hx
        rw [sum_eq_single_of_mem _ hkZ]
        · rw [room_key]
          by_cases hr : x i ∈ room A S i x
          · rw [if_pos hr, sum_eq_single_of_mem _ hr, if_pos ⟨rfl, rfl⟩, ← eq_update_key hu x]
            · ring
            · intro a _ ha
              rw [if_neg fun h' : key S i x = key S i x ∧ x i = a => ha h'.2.symm]; ring
          · rw [if_neg hr, zero_mul, mul_zero]
            refine sum_eq_zero fun a ha => ?_
            rw [if_neg fun h' : key S i x = key S i x ∧ x i = a => hr (h'.2 ▸ ha)]; ring
        · intro z _ hz
          refine sum_eq_zero fun a _ => ?_
          rw [if_neg fun h' : key S i x = z ∧ x i = a => hz h'.1.symm]; ring

end
end NL
