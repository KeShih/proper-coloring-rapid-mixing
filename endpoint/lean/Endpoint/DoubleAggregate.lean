import Endpoint.DoubleAlgebra

/-! # Summing the two-extension generator inequality -/

open Finset ColoringFiveQuarters Endpoint.Forest

namespace Endpoint.Multi

variable {V : Type*} [Fintype V] [DecidableEq V] {M : Multi V}
  {v : V} {x y : {i : V // i ≠ v}} {L : V → Finset ℕ} {T : Finset ℕ}

local notation "X" => {s // s ∈ Ω (support M) L}
local notation "U" => {s // s ∈ Ω (support (delete M v)) (L ∘ Subtype.val)}
local notation "π" => (offCenter (M := M) (L := L) v)
local notation "ρ" => (project M L v)
local notation "P" => (T.powersetCard 2)

theorem project_fiber_sum (hs : Function.Surjective π) (f : Finset X → ℝ) :
    (∑ j, f (fiber ρ j)) = ∑ u, f (fiber π u) := by
  let t := Function.surjInv (M.project_surjective L v)
  have ht (j) : ρ (t j) = j := Function.surjInv_eq _ _
  refine Fintype.sum_bijective (fun j => π (t j)) ?_ _ _ ?_
  · constructor
    · intro i j he
      have h := (M.project_eq L v _ _).mpr ((M.offCenter_eq L v _ _).mp he)
      simpa only [ht] using h
    · intro u
      obtain ⟨s, rfl⟩ := hs u
      exact ⟨ρ s, (M.offCenter_eq L v _ _).mpr ((M.project_eq L v _ _).mp (ht _))⟩
  · intro j
    exact congrArg f ((congrArg (fiber ρ) (ht j).symm).trans (M.fiber_project_eq L v (t j)))

private lemma pair_if_two {a b : ℕ} {p : Finset ℕ} (hab : a ≠ b)
    (hp : p.card = 2) (ha : a ∈ p) (hb : b ∈ p) : p = {a,b} :=
  (eq_of_subset_of_card_le (insert_subset ha (singleton_subset_iff.mpr hb))
    ((le_of_eq hp).trans_eq (card_pair hab).symm)).symm

variable (hT : T.card = 3) (hL : ∀ i, L i ⊆ T) (hv : L v = T)

include hT hL hv in
/-- A single ordinary state gives its exact square. Over two extensions
the two changed pairs are distinct, so the loss is the full sum of squares
of the differences between the two smaller pair generators. -/
theorem Ends.lower {A : Type*} [Fintype A] (hn : M.Ends v x y)
    {q : A → U} (hq : EqualChild q (fun u => u.val x = u.val y))
    (F : Finset ℕ → X → ℝ) (G : Finset ℕ → U → ℝ) (K : Finset ℕ → A → ℝ)
    (z : X → ℝ) (hz : ∀ j, ∑ s ∈ fiber ρ j, z s = 0)
    (hs : ∀ p ∈ P, ∀ s : X, s.val x.val ≠ s.val y.val → F p s = G p (π s))
    (hd : ∀ p ∈ P, ∀ (s : X) t, π s = q t →
      F p s = if s.val v ∈ p ∧ (q t).val x ∈ p then K p t else G p (q t))
    (ho : ∀ p ∈ P, ∀ t, (q t).val x ∉ p → K p t = G p (q t)) :
    2 * (∑ u, (∑ p ∈ P, G p u) ^ 2) + 2 * (∑ t, (∑ p ∈ P, K p t) ^ 2) -
      2 * (∑ p ∈ P, ∑ t, (K p t - G p (q t)) ^ 2) ≤
    2 * (∑ s, ((∑ p ∈ P, F p s) + z s) ^ 2) -
      ∑ j, 2 / (fiber ρ j).card * ∑ s ∈ fiber ρ j, z s ^ 2 := by
  have hsur := hn.surjective hT hL hv
  have hzero (u : U) : ∑ s ∈ fiber π u, z s = 0 := by
    obtain ⟨s,rfl⟩ := hsur u
    rw [← M.fiber_project_eq]
    exact hz _
  rw [project_fiber_sum hsur (fun d => 2 / d.card * ∑ s ∈ d, z s ^ 2)]
  have h := hq.lower π (fun s => ∑ p ∈ P, F p s) z
    (fun u => 2 * (∑ p ∈ P, G p u) ^ 2)
    (fun t => 2 * (∑ p ∈ P, K p t) ^ 2 - 2 * ∑ p ∈ P, (K p t - G p (q t)) ^ 2)
  suffices H : (∑ u, 2 * (∑ p ∈ P, G p u) ^ 2) +
      (∑ t, (2 * (∑ p ∈ P, K p t) ^ 2 - 2 * ∑ p ∈ P, (K p t - G p (q t)) ^ 2)) ≤
      2 * (∑ s, ((∑ p ∈ P, F p s) + z s) ^ 2) -
        ∑ u, 2 / (fiber π u).card * ∑ s ∈ fiber π u, z s ^ 2 by
    rw [sum_sub_distrib, ← mul_sum, ← mul_sum, ← mul_sum, sum_comm (s := univ) (t := P),
      ← add_sub_assoc] at H
    exact H
  apply h
  · intro u he
    obtain ⟨s,hf⟩ := card_eq_one.mp ((hn.count hT hL hv u).trans (if_neg he))
    have hsu : π s = u := (mem_filter.mp (show s ∈ fiber π u by simp [hf])).2
    have hz' := hzero u
    rw [hf, sum_singleton] at hz'
    have he' : s.val x.val ≠ s.val y.val := by rw [← hsu] at he; exact he
    have hsum : (∑ p ∈ P, F p s) = ∑ p ∈ P, G p u :=
      sum_congr rfl fun p hp => (hs p hp s he').trans (congrArg (G p) hsu)
    simp [doubleEnergy,hf,hz',hsum]
  intro t
  have he := (hq.range (q t)).mp ⟨t,rfl⟩
  obtain ⟨s,r,hsr,hf,h₁,h₂,hne,hc⟩ := hn.two hT hL hv (q t) he
  have hz' := hzero (q t)
  rw [hf, sum_pair hsr] at hz'
  have hi : s.val v ∈ T.erase ((q t).val x) := by simp [hc]
  have hj : r.val v ∈ T.erase ((q t).val x) := by simp [hc]
  have one (p) (hp : p ∈ P) (ha : (q t).val x ∈ p) :=
    pair_one (mem_powersetCard.mp hp).2 (mem_powersetCard.mp hp).1 ha
      (mem_erase.mp hi).1.symm (mem_erase.mp hj).1.symm hne hc
  have short (k : X) (hk : π k = q t) (hne' : k.val v ≠ (q t).val x)
      (p) (hp : p ∈ P) (hneq : F p k ≠ G p (q t)) :
      p = {k.val v, (q t).val x} := by
    rw [hd p hp k t hk] at hneq
    split at hneq
    · rename_i ha
      exact pair_if_two hne' (mem_powersetCard.mp hp).2 ha.1 ha.2
    exact (hneq rfl).elim
  have hfa := short s h₁ (mem_erase.mp hi).1
  have hfb := short r h₂ (mem_erase.mp hj).1
  unfold doubleEnergy
  rw [hf, sum_pair hsr, sum_pair hsr, card_pair hsr]
  norm_num
  refine double_pair_energy P (fun p => F p s) (fun p => F p r)
    (fun p => G p (q t)) (fun p => K p t) (z s) (z r) hz' ?_
    (fun i hi j hj hu hv => (hfa i hi hu).trans (hfa j hj hv).symm)
    (fun i hi j hj hu hv => (hfb i hi hu).trans (hfb j hj hv).symm) ?_
  · intro p hp
    rw [hd p hp s t h₁, hd p hp r t h₂]
    by_cases ha : (q t).val x ∈ p
    · rcases one p hp ha with ⟨hu,hv⟩ | ⟨hu,hv⟩ <;> simp [ha,hu,hv,add_comm]
    · simp [ha, ho p hp t ha]
  · intro p hp
    rw [hd p hp s t h₁, hd p hp r t h₂]
    by_cases ha : (q t).val x ∈ p
    · rcases one p hp ha with ⟨hu,hv⟩ | ⟨hu,hv⟩ <;> simp [ha,hu,hv]
    · simp [ha]

end Endpoint.Multi
