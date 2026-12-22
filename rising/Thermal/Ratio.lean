import Thermal.Paths
open Finset Function
noncomputable section
namespace Thermal
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {q Q m : ℕ} {s u : Finset V} {x σ y : V → ℕ} {i : V} {B b : ℝ}

lemma pin_card (hq : 0 < q) (hqQ : q ≤ Q) (hs : s.card ≤ m) (σ : V → ℕ) :
    ((pin q s σ).card : ℝ) ≤ (Q : ℝ)^m := by
  have hc : (pin q s σ).card ≤
      (Fintype.piFinset (fun _ : ↥s => range q)).card := by
    refine card_le_card_of_injOn (fun x i => x i.val) ?_ ?_
    · intro x hx
      exact Fintype.mem_piFinset.mpr fun i => in_space.mp (mem_filter.mp hx).1 _
    · intro x hx y hy he
      funext i
      by_cases hi : i ∈ s
      · exact congrFun he ⟨i, hi⟩
      · exact ((mem_filter.mp hx).2 i hi).trans ((mem_filter.mp hy).2 i hi).symm
  have hcs : (pin q s σ).card ≤ q^s.card := by
    simpa [Fintype.card_piFinset] using hc
  exact_mod_cast (hcs.trans (Nat.pow_le_pow_right hq hs)).trans (Nat.pow_le_pow_left hqQ m)

lemma weight_step (hB : 0 < B) (h1 : B ≤ 1) (hΔ : G.maxDegree ≤ Q)
    (hx : x ∈ space V q) (hy : y ∈ pin q {i} x) :
    B ^ Q * (law G hB).w x ≤ (law G hB).w y := by
  have hscore : B^Q ≤ score B (G.neighborFinset i) x (y i) := by
    rw [score_pow]
    apply pow_le_pow_of_le_one hB.le h1
    refine (card_filter_le _ _).trans ?_
    rw [SimpleGraph.card_neighborFinset_eq_degree]
    exact (G.degree_le_maxDegree i).trans hΔ
  rw [factor_single G hB hy,factor_single G hB (own hx {i}),mul_left_comm]
  exact mul_le_mul_of_nonneg_left ((mul_le_of_le_one_right (pow_nonneg hB.le _)
    (score_le hB h1 _ _ _)).trans hscore) (by positivity)

lemma weight_ratio (hB : 0 < B) (h1 : B ≤ 1) (hΔ : G.maxDegree ≤ Q)
    (hs : s.card ≤ m) (hx : x ∈ pin q s σ) (hy : y ∈ pin q s σ) :
    B ^ (Q*m) * (law G hB).w x ≤ (law G hB).w y := by
  suffices H : ∀ u ⊆ s, ∀ z ∈ pin q s σ, (∀ i ∉ u, z i = y i) →
      B ^ (Q*u.card) * (law G hB).w z ≤ (law G hB).w y by
    exact (mul_le_mul_of_nonneg_right
      (pow_le_pow_of_le_one hB.le h1 (Nat.mul_le_mul_left Q hs)) ((law G hB).pos x).le).trans
      (H s Subset.rfl x hx fun j hj =>
        ((mem_filter.mp hx).2 j hj).trans ((mem_filter.mp hy).2 j hj).symm)
  intro v
  induction v using Finset.induction_on with
  | empty =>
    intro _ z _ he
    rw [show z = y from funext fun j => he j (notMem_empty _)]
    simp
  | @insert j v hj ih =>
    intro hv z hz he
    obtain ⟨hjs,hvs⟩ := insert_subset_iff.mp hv
    have h := in_space.mp (mem_filter.mp hy).1 j
    have hw := change_mem hjs hz h
    have h' := change_mem (mem_singleton_self j) (own (mem_filter.mp hz).1 _) h
    rw [card_insert_of_notMem hj,Nat.mul_succ,pow_add,mul_assoc]
    refine (mul_le_mul_of_nonneg_left (weight_step hB h1 hΔ (mem_filter.mp hz).1 h')
      (by positivity)).trans (ih hvs _ hw ?_)
    intro k hk
    by_cases hkj : k = j
    · simp [hkj]
    · simp [hkj, he k (by simp [hkj,hk])]

lemma clean_max (hB : 0 < B) (h1 : B ≤ 1) (hx : x ∈ pin q s σ)
    (hc : Clean G s x) (hy : y ∈ pin q s σ) : (law G hB).w y ≤ (law G hB).w x := by
  have he : Potts.mono G x = Potts.mono (inside G sᶜ) y := by
    rw [external_eq G hy, ← external_eq G hx]
    ext e
    induction e using Sym2.ind with
    | h i j =>
      rw [Potts.Counting.mem_mono_mk,Potts.Counting.mem_mono_mk]
      refine ⟨fun h => ⟨⟨h.1,mem_compl.mpr ?_,mem_compl.mpr ?_⟩,h.2⟩,fun h => ⟨h.1.1,h.2⟩⟩
      · exact fun hi => hc i hi j h.1 h.2.symm
      · exact fun hj => hc j hj i h.1.symm h.2
  have hsub : Potts.mono G x ⊆ Potts.mono G y := by
    rw [he]
    intro e hh
    induction e using Sym2.ind with
    | h i j =>
      have h := Potts.Counting.mem_mono_mk.mp hh
      exact Potts.Counting.mem_mono_mk.mpr ⟨h.1.1,h.2⟩
  exact pow_le_pow_of_le_one hB.le h1 (card_le_card hsub)

lemma heavier (hB : 0 < B) (h1 : B ≤ 1) (hq : G.maxDegree + 2 ≤ q)
    (hx : x ∈ pin q s σ) (hc : ¬Clean G s x) :
    ∃ i ∈ s, ∃ y ∈ pin q s σ, y ∈ pin q {i} x ∧ (law G hB).w x ≤ B * (law G hB).w y := by
  unfold Clean at hc
  push Not at hc
  obtain ⟨i,hi,j,hij,he⟩ := hc
  obtain ⟨a,ha,_,hfree⟩ := fresh_color hq x i 0
  exact ⟨i,hi,_,change_mem hi hx ha,change_mem (mem_singleton_self i)
    (own (mem_filter.mp hx).1 _) ha,
    (fresh_weight hB h1 (mem_filter.mp hx).1 ha hfree).2 ⟨j,hij,he⟩⟩

end Thermal
