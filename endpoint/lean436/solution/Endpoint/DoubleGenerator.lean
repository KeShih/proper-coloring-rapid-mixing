import Endpoint.DoubleAggregate
import Endpoint.DoubleState
import Endpoint.DoubleOutside
import Endpoint.MultiParallelSigns

/-! # Generator lower bounds at a full-list vertex of degree two -/

open Finset ColoringFiveQuarters Endpoint.Forest
open scoped Classical

namespace Endpoint.Multi

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] (M : Multi V)
  (L : V → Finset ℕ) (σ : V → ℕ) (w : V → ℝ) {T : Finset ℕ}

local notation "X" => {s // s ∈ Ω (support M) L}

/-- The generator in the bracket at the boundary mass vector. -/
abbrev doubleTotal (f : X → ℝ) :=
  total (M.rows L σ) (slow (M.rows L σ) (M.weight L σ w) f)

lemma doubleTotal_sum (hL : ∀ i, L i ⊆ T) (f : X → ℝ) (s : X) :
    (∑ p ∈ T.powersetCard 2, M.doubleAction L σ w p f s) = M.doubleTotal L σ w f s :=
  (M.total_doubleAction L σ hL w f s).symm

variable {M L w} {v : V} {x y : {i : V // i ≠ v}}
  (τ : {i : V // i ≠ v} → ℕ)
  (hT : T.card = 3) (hL : ∀ i, L i ⊆ T) (hv : L v = T) (hw : w v = 0)
  (g : ({i : V // i ≠ v} → ℕ) → ℝ) (z : ↥(Ω M.support L) → ℝ)
  (hz : ∀ j, ∑ s ∈ fiber (M.project L v) j, z s = 0)

local notation "Y" => {i : V // i ≠ v}
local notation "N" => (delete M v)
local notation "J" => (L ∘ Subtype.val)
local notation "r" => (w ∘ Subtype.val)
local notation "U" => {s // s ∈ Ω (support N) J}
local notation "π" => (offCenter (M := M) (L := L) v)
local notation "ρ" => (project M L v)
local notation "P" => (T.powersetCard 2)

include hT hL hv hw hz in
/-- The second child is the contraction of the two distinct endpoints.
Its entire squared difference from the deletion generator is charged pairwise. -/
theorem TwoNeighbors.generator_lower (hn : M.TwoNeighbors v x y)
    (hxy : ¬ (N).support.Adj x y) (τ' : {i : Y // i ≠ y} → ℕ) :
    2 * (∑ u, ((N).doubleTotal J τ r (fun u => g u.val) u) ^ 2) +
      2 * (∑ t, (((N).contract hn.ne hxy).doubleTotal (contractList hn.ne J) τ'
        (contractMass hn.ne r) (fun t => g (t.val ∘ merge hn.ne)) t) ^ 2) -
      2 * (∑ p ∈ P, ∑ t,
        (((N).contract hn.ne hxy).doubleAction (contractList hn.ne J) τ'
          (contractMass hn.ne r) p (fun t => g (t.val ∘ merge hn.ne)) t -
          (N).doubleAction J τ r p (fun u => g u.val) (contractPull hn.ne hxy J t)) ^ 2) ≤
    2 * (∑ s, (M.doubleTotal L σ w (fun s => g (π s).val) s + z s) ^ 2) -
      ∑ j, 2 / (fiber ρ j).card * ∑ s ∈ fiber ρ j, z s ^ 2 := by
  have hJ (i : Y) : J i ⊆ T := hL i.val
  have hK (i : {j : Y // j ≠ y}) : contractList hn.ne J i ⊆ T :=
    fun _ ha => hJ i.val ((mem_contractList ..).mp ha i.val (by simp))
  have H := hn.ends.lower hT hL hv (contract_child hn.ne hxy J)
    (fun p => M.doubleAction L σ w p (fun s => g (π s).val))
    (fun p => (N).doubleAction J τ r p (fun u => g u.val))
    (fun p => ((N).contract hn.ne hxy).doubleAction (contractList hn.ne J) τ'
      (contractMass hn.ne r) p (fun t => g (t.val ∘ merge hn.ne))) z hz
  simp only [doubleTotal_sum _ _ _ _ hL, doubleTotal_sum _ _ _ _ hJ,
    doubleTotal_sum _ _ _ _ hK] at H
  apply H
  · intro p hp s he
    obtain ⟨hl,hc⟩ := mem_powersetCard.mp hp
    exact hn.action_unequal σ τ hc (hv.symm ▸ hl) hw g s he
  · intro p hp s t ht
    obtain ⟨hl,hc⟩ := mem_powersetCard.mp hp
    have hc' : ∀ i : Y, s.val i.val = t.val (merge hn.ne i) :=
      fun i => congrArg (fun u : U => u.val i) ht
    split
    · rename_i he
      refine joined_doubleAction σ hn.ne hxy τ' hn hc (hv.symm ▸ hl) hw _ _ ?_
        ⟨hc', he.1, ?_⟩
      · exact fun _ _ e => congrArg g (funext e.1)
      · simpa only [contractPull,Function.comp_apply,merge_x] using he.2
    · rename_i he
      rw [← ht]
      exact hn.action_delete σ τ hc (hv.symm ▸ hl) hw g s
        fun h => he ⟨h.1, by rw [← ht]; exact h.2.1⟩
  · intro p hp t ht
    exact contract_outside hn.ne hxy J τ τ' r (mem_powersetCard.mp hp).2 g t
      (by simpa only [contractPull,Function.comp_apply,merge_x] using ht)

include hT hL hv hw hz in
/-- Adjacent endpoints cannot have equal colors, so the second child is empty. -/
theorem TwoNeighbors.generator_adj (hn : M.TwoNeighbors v x y)
    (hxy : (N).support.Adj x y) :
    2 * (∑ u, ((N).doubleTotal J τ r (fun u => g u.val) u) ^ 2) ≤
    2 * (∑ s, (M.doubleTotal L σ w (fun s => g (π s).val) s + z s) ^ 2) -
      ∑ j, 2 / (fiber ρ j).card * ∑ s ∈ fiber ρ j, z s ^ 2 := by
  have hJ (i : Y) : J i ⊆ T := hL i.val
  let q : Empty → U := Empty.elim
  have hq : EqualChild q (fun u => u.val x = u.val y) :=
    ⟨(fun t => nomatch t), fun u => iff_of_false (fun ⟨t,_⟩ => nomatch t)
      (((mem_Ω_iff ..).mp u.property).2 x y hxy)⟩
  have H := hn.ends.lower hT hL hv hq
    (fun p => M.doubleAction L σ w p (fun s => g (π s).val))
    (fun p => (N).doubleAction J τ r p (fun u => g u.val))
    (fun _ _ => 0) z hz
    (fun _ hp s he => hn.action_unequal σ τ (mem_powersetCard.mp hp).2
      (hv.symm ▸ (mem_powersetCard.mp hp).1) hw g s he)
    (fun _ _ _ t => nomatch t) (fun _ _ t => nomatch t)
  simpa only [doubleTotal_sum _ _ _ _ hL, doubleTotal_sum _ _ _ _ hJ,
    Fintype.sum_empty, sum_const_zero, mul_zero, add_zero, sub_zero] using H

local notation "B" a => (Function.update J x (singleton a : Finset ℕ))

include hT hL hv hz in
/-- Two parallel edges freeze the incident component in one extension.
Summing the pinned problems counts every deletion state exactly once. -/
theorem ParallelNeighbor.generator_lower (hn : M.ParallelNeighbor v x) :
    2 * (∑ u, ((N).doubleTotal J τ r (fun u => g u.val) u) ^ 2) +
      2 * (∑ a : ↥(J x), ∑ t, ((N).doubleTotal (B a.val) τ r (fun t => g t.val) t) ^ 2) -
      2 * (∑ p ∈ P, ∑ a : ↥(J x), ∑ t,
        ((N).doubleAction (B a.val) τ r p (fun t => g t.val) t -
          (N).doubleAction J τ r p (fun u => g u.val)
            (pinPull (M := N) x J a.property t)) ^ 2) ≤
    2 * (∑ s, (M.doubleTotal L σ w (fun s => g (π s).val) s + z s) ^ 2) -
      ∑ j, 2 / (fiber ρ j).card * ∑ s ∈ fiber ρ j, z s ^ 2 := by
  have hJ (i : Y) : J i ⊆ T := hL i.val
  have hB (a : ↥(J x)) (i : Y) : (B a.val) i ⊆ T := by
    by_cases he : i = x
    · simpa [he] using hJ x a.property
    simpa [he] using hJ i
  let G := fun p => (N).doubleAction J τ r p (fun u => g u.val)
  let K := fun p (t : (N).Pinned J x) =>
    (N).doubleAction (B t.1.val) τ r p (fun u => g u.val) t.2
  have ho (p) (hp : p ∈ P) (t : (N).Pinned J x)
      (ht : ((N).forgetPin J x t).val x ∉ p) : K p t = G p ((N).forgetPin J x t) := by
    have ha : t.1.val ∉ p := by
      rw [← pin_value (M := N) x J t.2]
      exact ht
    exact (N).pin_action_outside J τ r x g (mem_powersetCard.mp hp).2 t.1 ha t.2
  have H := hn.ends.lower hT hL hv ((N).pin_child J x)
    (fun p => M.doubleAction L σ w p (fun s => g (π s).val)) G K z hz
    (fun _ _ _ e => (e rfl).elim) (by
      intro p hp s t ht
      have hc := (mem_powersetCard.mp hp).2
      have eq : ∀ i : Y, s.val i.val = t.2.val i := fun i =>
        congrArg (fun u : U => u.val i) ht
      by_cases he : s.val v ∈ p
      · have he' : M.doubleAction L σ w p (fun s => g (π s).val) s = K p t := by
          refine passive_doubleAction σ τ hc _ _ ?_
            (passive_parallel hn hc eq he t.1.val)
          exact fun _ _ e => congrArg g (funext e.color)
        rw [he']
        split
        · rfl
        · rename_i h
          exact ho p hp t (fun h' => h ⟨he,h'⟩)
      · rw [if_neg (fun h => he h.1), ← ht]
        refine passive_doubleAction σ τ hc _ _ ?_ (passive_outside (fun _ => rfl) he)
        exact fun _ _ e => congrArg g (funext e.color)) ho
  simp only [K, G, Fintype.sum_sigma, forgetPin, doubleTotal_sum _ _ _ _ hL,
    doubleTotal_sum _ _ _ _ hJ, doubleTotal_sum _ _ _ _ (hB _)] at H
  exact H

end
end Endpoint.Multi
