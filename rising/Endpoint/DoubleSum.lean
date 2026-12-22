import Endpoint.DoubleCount

/-! # Summing a pair contribution over the deletion fibers -/

open Finset ColoringFiveQuarters Endpoint.Forest

namespace Endpoint.Multi

variable {V : Type*} [Fintype V] [DecidableEq V] {M : Multi V}
  {v : V} {x y : {i : V // i ≠ v}} {L : V → Finset ℕ} {T p : Finset ℕ}

local notation "X" => {s // s ∈ Ω (support M) L}
local notation "Y" => {i : V // i ≠ v}
local notation "N" => (delete M v)
local notation "J" => (L ∘ Subtype.val)
local notation "U" => {s // s ∈ Ω (support N) J}
local notation "π" => (offCenter (M := M) (L := L) v)

lemma pair_one {a b c : ℕ} (hp : p.card = 2) (hpT : p ⊆ T) (ha : a ∈ p)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (he : T.erase a = {b,c}) :
    (b ∈ p ∧ c ∉ p) ∨ (c ∈ p ∧ b ∉ p) := by
  have hm : (p.erase a).card = 1 := by rw [card_erase_of_mem ha,hp]
  obtain ⟨d,hd⟩ := card_eq_one.mp hm
  have he' : d ∈ ({b,c} : Finset ℕ) := by
    rw [← he]
    exact erase_subset_erase a hpT (by simp [hd])
  have hb : b ∈ p ↔ b = d := by
    simpa [hab.symm] using (show b ∈ p.erase a ↔ b ∈ ({d} : Finset ℕ) by rw [hd])
  have hc : c ∈ p ↔ c = d := by
    simpa [hac.symm] using (show c ∈ p.erase a ↔ c ∈ ({d} : Finset ℕ) by rw [hd])
  simp only [mem_insert, mem_singleton] at he'
  rcases he' with rfl | rfl <;> simp [hb,hc,hbc,hbc.symm]

variable (hT : T.card = 3) (hL : ∀ i, L i ⊆ T) (hv : L v = T)
  (hp : p.card = 2) (hpT : p ⊆ T)

include hT hL hv hp hpT in
theorem Ends.sum_match {A : Type*} [Fintype A] (hn : M.Ends v x y)
    {q : A → U} (hq : EqualChild q (fun u => u.val x = u.val y))
    (F : X → ℝ) (G : U → ℝ) (K : A → ℝ)
    (hs : ∀ s : X, ¬ (s.val v ∈ p ∧ s.val x.val ∈ p ∧ s.val y.val ∈ p) → F s = G (π s))
    (hu : ∀ s : X, s.val x.val ≠ s.val y.val → F s = G (π s))
    (hd : ∀ (s : X) t, s.val v ∈ p ∧ s.val x.val ∈ p ∧ s.val y.val ∈ p →
      π s = q t → F s = K t)
    (ho : ∀ t, (q t).val x ∉ p → K t = G (q t)) :
    (∑ s, F s) = (∑ u, G u) + ∑ t, K t := by
  rw [← sum_fiberwise univ π F]
  apply hq.sum
  · intro u he
    obtain ⟨s,hf⟩ := card_eq_one.mp ((hn.count hT hL hv u).trans (if_neg he))
    have hsu : π s = u := (mem_filter.mp (show s ∈ fiber π u by simp [hf])).2
    change (∑ k ∈ fiber π u, F k) = _
    rw [hf,sum_singleton, ← hsu]
    rw [← hsu] at he
    exact hu s he
  intro t
  have he := (hq.range (q t)).mp ⟨t,rfl⟩
  obtain ⟨s,r,hsr,hf,h₁,h₂,hne,hc⟩ := hn.two hT hL hv (q t) he
  have step (k : X) (hk : π k = q t) :
      F k = if k.val v ∈ p ∧ (q t).val x ∈ p then K t else G (q t) := by
    have hx : k.val x.val = (q t).val x := congrArg (fun u : U => u.val x) hk
    have hy : k.val y.val = (q t).val x := (congrArg (fun u : U => u.val y) hk).trans he.symm
    split
    · rename_i h
      exact hd k t ⟨h.1,hx.symm ▸ h.2,hy.symm ▸ h.2⟩ hk
    · rename_i h
      exact (hs k (fun e => h ⟨e.1,hx ▸ e.2.1⟩)).trans (congrArg G hk)
  change (∑ k ∈ fiber π (q t), F k) = _
  rw [hf, sum_pair hsr, step s h₁, step r h₂]
  by_cases ha : (q t).val x ∈ p
  · have hi : s.val v ∈ T.erase ((q t).val x) := by simp [hc]
    have hj : r.val v ∈ T.erase ((q t).val x) := by simp [hc]
    rcases pair_one hp hpT ha (mem_erase.mp hi).1.symm (mem_erase.mp hj).1.symm hne hc
      with ⟨hi,hj⟩ | ⟨hi,hj⟩ <;> simp [hi,hj,ha,add_comm]
  · simp [ha, ho t ha]

include hT hL hv hp hpT in
theorem TwoNeighbors.sum_match (hn : M.TwoNeighbors v x y) (hxy : ¬ (N).support.Adj x y)
    (F : X → ℝ) (G : U → ℝ)
    (K : ↥(Ω ((N).contract hn.ne hxy).support (contractList hn.ne J)) → ℝ)
    (hs : ∀ s : X, ¬ (s.val v ∈ p ∧ s.val x.val ∈ p ∧ s.val y.val ∈ p) → F s = G (π s))
    (hd : ∀ (s : X) t, s.val v ∈ p ∧ s.val x.val ∈ p ∧ s.val y.val ∈ p →
      π s = contractPull hn.ne hxy J t → F s = K t)
    (ho : ∀ t, t.val ⟨x,hn.ne⟩ ∉ p → K t = G (contractPull hn.ne hxy J t)) :
    (∑ s, F s) = (∑ u, G u) + ∑ t, K t := by
  refine hn.ends.sum_match hT hL hv hp hpT (contract_child hn.ne hxy J) F G K hs ?_ hd ?_
  · exact fun s h => hs s fun e => h (hn.same_color hp s e.1 e.2.1 e.2.2)
  · simpa only [contractPull,Function.comp_apply,merge_x] using ho

include hT hL hv hp in
theorem TwoNeighbors.sum_adj (hn : M.TwoNeighbors v x y) (hxy : (N).support.Adj x y)
    (F : X → ℝ) (G : U → ℝ)
    (hs : ∀ s : X, ¬ (s.val v ∈ p ∧ s.val x.val ∈ p ∧ s.val y.val ∈ p) → F s = G (π s)) :
    (∑ s, F s) = ∑ u, G u := by
  rw [← sum_fiberwise univ π F]
  refine sum_congr rfl fun u _ => ?_
  have he := ((mem_Ω_iff ..).mp u.property).2 x y hxy
  obtain ⟨s,hf⟩ := card_eq_one.mp ((hn.ends.count hT hL hv u).trans (if_neg he))
  have hsu : π s = u := (mem_filter.mp (show s ∈ fiber π u by simp [hf])).2
  change (∑ k ∈ fiber π u, F k) = _
  rw [hf,sum_singleton, ← hsu]
  rw [← hsu] at he
  exact hs s fun e => he (hn.same_color hp s e.1 e.2.1 e.2.2)

include hT hL hv hp hpT in
theorem ParallelNeighbor.sum_match (hn : M.ParallelNeighbor v x)
    (F : X → ℝ) (G : U → ℝ) (K : (N).Pinned J x → ℝ)
    (hs : ∀ s : X, s.val v ∉ p → F s = G (π s))
    (hd : ∀ (s : X) t, s.val v ∈ p → π s = (N).forgetPin J x t → F s = K t)
    (ho : ∀ t, ((N).forgetPin J x t).val x ∉ p → K t = G ((N).forgetPin J x t)) :
    (∑ s, F s) = (∑ u, G u) + ∑ t, K t := by
  refine hn.ends.sum_match hT hL hv hp hpT ((N).pin_child J x) F G K ?_
    (fun s h => (h rfl).elim) (fun s t e => hd s t e.1) ho
  intro s h
  by_cases e : s.val v ∈ p
  · have he := ((N).pin_child J x).range (π s)
    obtain ⟨t,ht⟩ := he.mpr rfl
    have hx : (π s).val x ∉ p := fun a => h ⟨e,a,a⟩
    exact (hd s t e ht.symm).trans ((ho t (ht.symm ▸ hx)).trans (congrArg G ht))
  exact hs s e

end Endpoint.Multi
