import Endpoint.MultiChargesState

/-! # Transferring the spare-weighted action to the contracted graph -/

open Finset ColoringFiveQuarters Endpoint.Forest Endpoint.Palette.LeafEnergy
open scoped Classical

namespace Endpoint.Multi

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] {M : Multi V}
  {v : V} {x y : {i : V // i ≠ v}} {L : V → Finset ℕ}
  {T p : Finset ℕ} {w : V → ℝ}

local notation "X" => {s // s ∈ Ω (support M) L}
local notation "Y" => {i : V // i ≠ v}
local notation "J" => (L ∘ Subtype.val)
local notation "N" => (delete M v)
local notation "r" => (w ∘ Subtype.val)
local notation "U" => {u // u ∈ Ω (support (delete M v)) J}
local notation "Z" => {i : Y // i ≠ y}


private theorem credit_term (a b e t q : ℝ) (P : Prop) [Decidable P] :
    a * (b * ((e + q * (if P then 1 else 0)) * t)) =
    a * (b * (e * t)) + q * (a * (b * (if P then t else 0))) := by
  split_ifs <;> ring

private theorem mix_credit (σ : V → ℕ) (i : V) (q : ℝ) (f : X → ℝ) (s : X)
    {W : Type*} [DecidableEq W] {a R : W → ℝ} (F : Finset V → Finset W)
    (hF : ∀ d, (∑ x ∈ F d, a x) = ∑ x ∈ d, w x) (hr : Palette.Generic w)
    (hc : ∀ d, (∑ x ∈ F d, R x) = (∑ x ∈ d, M.spare L x) +
      q * (if i ∈ d then 1 else 0))
    (hs : s.val i ∈ p) :
    mix (M.rows L σ) (M.pairRows L σ p) (fun k => (M.trees L σ k).image F)
      (clean a R) f s = M.credit L σ w p i q f s := by
  unfold credit spareAction hitAction mix
  rw [mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun k _ => ?_
  have hn := M.trees_nonempty L σ k
  simp only [clean, image_min_eq F hF hr hn, factor_image F hF hn, hc, hs, and_true]
  exact credit_term _ _ _ _ _ _

theorem TwoNeighbors.charge_contract (hn : M.TwoNeighbors v x y)
    (hxy : ¬ (N).support.Adj x y) (σ : V → ℕ) (τ' : Z → ℕ)
    (hT : T.card = 3) (hv : L v = T) (hp : p.card = 2) (hpT : p ⊆ T) (hw : w v = 0)
    (hr' : Palette.Generic (contractMass hn.ne r))
    (g : (Y → ℕ) → ℝ) (s : X)
    (u : ↥(Ω ((N).contract hn.ne hxy).support (contractList hn.ne J)))
    (hc : s.val v ∈ p) (hx : s.val x.val ∈ p)
    (he : offCenter v s = contractPull hn.ne hxy J u) :
    M.spareAction L σ w p (fun t => g (offCenter v t).val) s =
      ((N).contract hn.ne hxy).credit (contractList hn.ne J) τ' (contractMass hn.ne r)
        p ⟨x,hn.ne⟩ (((L x.val ∪ L y.val).card : ℝ) - 1) (fun t => g (t.val ∘ merge hn.ne)) u := by
  have hl : p ⊆ L v := hv.symm ▸ hpT
  have hu : u.val ⟨x,hn.ne⟩ ∈ p := by
    have hx' : (offCenter v s).val x ∈ p := hx
    rw [he] at hx'
    simpa [contractPull] using hx'
  have ha : joinedMatch v hn.ne hxy L p s u :=
    ⟨fun i => congrFun (congrArg Subtype.val he) i, hc, hu⟩
  rw [spareAction, joined_mix v hn.ne hxy L hn σ τ' hp hl (clean w (M.spare L))
    (fun t => g (offCenter v t).val) (fun t => g (t.val ∘ merge hn.ne))
    (fun _ _ e => congrArg g (funext e.1)) ha]
  exact mix_credit τ' _ _ _ _ (Multi.joined v hn.ne)
    (fun d => mass_joined v hn.ne d hw) hr' (hn.charge_joined hxy hv hT) hu

end
end Endpoint.Multi
