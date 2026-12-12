import Endpoint.MultiTwoLeafEnergy
import Endpoint.MultiTwoLeafCharge
import Endpoint.DoubleBefore

/-! # The multigraph induction step for a leaf with two available colors -/

open Finset ColoringFiveQuarters Endpoint.Forest Endpoint.Pinning
open Endpoint.Palette.LeafEnergy
open Endpoint.Palette.TwoLeaf (pinList)
open scoped Classical

namespace Endpoint.Multi

noncomputable section

universe u

variable {V : Type u} [Fintype V] [DecidableEq V] {M : Multi V} {v : V}
  {L : V → Finset ℕ} {x : {i : V // i ≠ v}} {p T : Finset ℕ} {a b α β γ : ℕ}
  (σ : V → ℕ) (τ : {i : V // i ≠ v} → ℕ)

local notation "Y" => {i : V // i ≠ v}
local notation "N" => (M.delete v)
local notation "J" => (L ∘ Subtype.val)
local notation "K" => (pinList J x γ)
local notation "X" => {s // s ∈ Ω M.support L}
local notation "U" => {s // s ∈ Ω (support N) J}
local notation "U'" => {s // s ∈ Ω (support N) K}

private theorem pair_bound (hL : ∀ i, L i ⊆ T) (w : V → ℝ) (h : M.Bound L σ w)
    (f : X → ℝ) :
    cost (fun k => ∑ j ∈ chooseMin w (M.trees L σ k), M.spare L j)
      (slow (M.rows L σ) (M.weight L σ w) f) ≤
    2 * ∑ s : X, (∑ p ∈ T.powersetCard 2, M.doubleAction L σ w p f s)^2 := by
  have hh := h (fun k => chooseMin w (M.trees L σ k))
    (fun k => choose_spec w (M.trees_nonempty L σ k)) f
  simp_rw [M.total_doubleAction L σ hL w f] at hh
  exact hh

local notation "π" => (offCenter (M := M) (L := L) v)
local notation "Z" => (unpinEquiv N J x γ)
local notation "E" => (univ.filter (fun z : U => Subtype.val z x = γ))

variable (hn : M.OneNeighbor v x) (hL : ∀ i, L i ⊆ T) (hT : T = {α,β,γ})
  (ha : α ≠ β) (hb : α ≠ γ) (hg : β ≠ γ) (hl : L v = {α,β})
  (w : V → ℝ) (hw : w v = 0)
  (f : ↥(Ω M.support L) → ℝ)
  (g : ↥(Ω (M.delete v).support (fun i => L i.val)) → ℝ)
  (g' : ↥(Ω (M.delete v).support (pinList (fun i => L i.val) x γ)) → ℝ)
  (hf : ∀ s u, (∀ j : {i : V // i ≠ v}, s.val j.val = u.val j) → f s = g u)
  (hf' : ∀ s u, (∀ j : {i : V // i ≠ v}, s.val j.val = u.val j) → f s = g' u)

local notation "r" => (fun i : Y => w (Subtype.val i))
local notation "F" => (M.doubleAction L σ w)
local notation "A" => (doubleAction N J τ r)
local notation "A'" => (doubleAction N K τ r)
local notation "δ" => (leafDelta (M := M) (v := v) (L := L) (x := x) (γ := γ) τ w g g')

include τ hn hL hT ha hb hg hl hw hf hf' in
private theorem twoLeaf_bound (ih : Before.{u} (Fintype.card V))
    (hcard : T.card = 3) (hp : ∀ j, j ≠ v → 0 < w j)
    (hu : ∀ d e : Finset V, v ∉ d → v ∉ e → (∑ i ∈ d, w i) = (∑ i ∈ e, w i) → d = e)
    (d : M.Mode L σ → Finset V) (hd : Wins (M.trees L σ) (fun D => ∑ i ∈ D, w i) d)
    (he : ∀ u : U', g ((N).unpin J x γ u) = g' u) :
    let a := slow (M.rows L σ) (M.weight L σ w) f
    cost (fun k => ∑ i ∈ d k, M.spare L i) a ≤
      ∑ j, fiberEnergy (fiber (M.project L v) j) 1 (total (M.rows L σ) a) := by
  intro a
  have hJ : ∀ j : Y, J j ⊆ T := fun j => hL j.val
  have hK : ∀ j : Y, K j ⊆ T := by
    intro j
    by_cases h : j = x
    · subst j
      simp only [pinList]
      exact inter_subset_left.trans (hJ x)
    · simpa [pinList,h] using hJ j
  have h₀ := pair_bound τ hJ r (M.before_delete v ih hcard.le hL hp hu τ) g
  have h₁ := pair_bound τ hK r (M.before_delete_lists v ih hcard.le hp hu K hK τ) g'
  have hq := twoLeafCharge σ τ hn hL hT ha hb hg hl w hw hu d hd f g g' hf hf'
  have hα := twoLeaf_delta τ w g g' (card_pair hb) (by simp) hp he
  have hβ := twoLeaf_delta τ w g g' (card_pair hg) (by simp) hp he
  have hen := twoLeaf_energy σ τ hn hL hT ha hb hg hl w hw f g g' hf hf'
  have htot : total (M.rows L σ) a =
      fun s => ∑ p ∈ T.powersetCard 2, M.doubleAction L σ w p f s :=
    funext (M.total_doubleAction L σ hL w f)
  rw [htot,← hen,mul_add (2 : ℝ)]
  exact hq.trans (sub_le_sub (add_le_add h₀ h₁) (add_le_add hα hβ))

/-- For a leaf with two colors, the induction hypothesis is used on the
ordinary deletion and on the deletion with the neighbor pinned to the
third color. -/
theorem twoLeaf_bracket (M : Multi V) (L : V → Finset ℕ) (σ : V → ℕ)
    (ih : Before.{u} (Fintype.card V)) {T : Finset ℕ}
    (hT : T.card = 3) (hL : ∀ i, L i ⊆ T)
    (v : V) (hdeg : M.degree v = 1) (hsize : (L v).card = 2)
    (w : V → ℝ) (hw : w v = 0) (hp : ∀ i, i ≠ v → 0 < w i)
    (hu : ∀ d e : Finset V, v ∉ d → v ∉ e →
      (∑ i ∈ d, w i) = (∑ i ∈ e, w i) → d = e)
    (d : M.Mode L σ → Finset V) (hd : Wins (M.trees L σ) (fun D => ∑ i ∈ D, w i) d) :
    Bracket (M.rows L σ) (M.weight L σ w) (fun k => ∑ i ∈ d k, M.spare L i)
      (M.project L v) (M.spare L v) := by
  obtain ⟨x,hn⟩ := M.degree_one_cases v hdeg
  obtain ⟨α,β,ha,hl⟩ := card_eq_two.mp hsize
  have hsub : ({α,β} : Finset ℕ) ⊆ T := by rw [← hl]; exact hL _
  have hrem : (T \ {α,β}).card = 1 := by rw [card_sdiff_of_subset hsub,hT]; simp [ha]
  obtain ⟨γ,hγ⟩ := card_eq_one.mp hrem
  have hmiss := (mem_sdiff.mp (show γ ∈ T \ {α,β} by rw [hγ]; simp)).2
  have hb : α ≠ γ := fun h => hmiss (by simp [h])
  have hg : β ≠ γ := fun h => hmiss (by simp [h])
  have htriple : T = {α,β,γ} := by
    rw [← union_sdiff_of_subset hsub,hγ]
    ext j
    simp
  have hr : M.spare L v = 1 := by norm_num [spare,hsize,hdeg]
  rw [hr]
  refine bracket_of_energy ?_ ?_
  · intro j
    obtain ⟨s,rfl⟩ := M.project_surjective L v j
    rw [M.fiber_project_eq L v]
    by_cases h : (offCenter v s).val x = γ
    · obtain ⟨s,t,hne,he,_⟩ := twoColor_ext hn ha hb hg hl _ h
      exact Or.inr ⟨rfl,by rw [he,card_pair hne]⟩
    · exact Or.inl (by rw [oneColor_ext hn hL htriple ha hl _ h,Nat.cast_one])
  intro u a b
  refine ⟨?_,?_⟩
  · intro j h s hs t ht
    have he : (fiber (M.project L v) j).card = 1 := by exact_mod_cast h
    obtain ⟨z,hz⟩ := card_eq_one.mp he
    rw [hz,mem_singleton] at hs ht
    rw [hs,ht]
  let τ := fun j : {i : V // i ≠ v} => σ j.val
  have hs := offCenter_two_surjective hn hL htriple ha hb hg hl
  let g := fun z : ↥(Ω (M.delete v).support (fun j => L j.val)) =>
    u (M.project L v (hs z).choose)
  have hf (s : ↥(Ω M.support L)) (z : ↥(Ω (M.delete v).support (fun j => L j.val)))
      (hc : ∀ j : {i : V // i ≠ v}, s.val j.val = z.val j) :
      (u ∘ M.project L v) s = g z := by
    apply congrArg u
    refine (M.project_eq L v ..).mpr ((M.offCenter_eq L v ..).mp ?_)
    exact (show offCenter v s = z from Subtype.ext (funext hc)).trans (hs z).choose_spec.symm
  let g' := g ∘ (M.delete v).unpin (fun j => L j.val) x γ
  exact twoLeaf_bound σ τ hn hL htriple ha hb hg hl w hw (u ∘ M.project L v) g g'
    hf (fun s z hc => hf _ ((M.delete v).unpin _ x γ z) hc)
    ih hT hp hu d hd (fun _ => rfl)

end
end Endpoint.Multi
