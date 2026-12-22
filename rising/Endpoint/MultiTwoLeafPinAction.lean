import Endpoint.MultiTwoLeafPinMap
import Endpoint.DoubleAction

/-! # Pair operators after intersecting a list with a singleton -/

open Finset ColoringFiveQuarters Endpoint.Forest Endpoint.Pinning
open Endpoint.Palette.LeafEnergy Endpoint.Palette.Isolated
open Endpoint.Palette.TwoLeaf (pinList)
open scoped Classical

namespace Endpoint.Multi

noncomputable section

section RemoveEmpty

variable {K K' S S' D : Type*} [Fintype S] [Fintype S'] [DecidableEq K] [DecidableEq K']
  [DecidableEq D] [Fintype D] {R : S → S' → Prop}
  {ψ : K → S → ℝ} {φ : K' → S' → ℝ} {P : Finset K} {Q : Finset K'}
  {m : K → Finset D} {n : K' → Finset D}

/-- The multiplier vanishes on empty masks. This allows a projection to
lose all its marks under pinning. -/
private lemma mix_remove_empty [Nonempty D] (hp : Ortho ψ P) (hq : Ortho φ Q)
    (hn : ∀ k, (n k).Nonempty)
    (h : ∀ d, Intertwine R ψ φ (P.filter fun k => d ∈ m k) (Q.filter fun k => d ∈ n k))
    (w : Finset D → ℝ) (hw : w ∅ = 0) (f : S → ℝ) (g : S' → ℝ)
    (hf : ∀ x y, R x y → f x = g y) {x : S} {y : S'} (hr : R x y) :
    mix ψ P m w f x = mix φ Q n w g y := by
  let A := P.filter fun k => (m k).Nonempty
  let u := fun k => if (m k).Nonempty then m k else {Classical.arbitrary D}
  have hu : ∀ k, (u k).Nonempty := by
    intro k
    unfold u
    split
    · assumption
    · exact singleton_nonempty _
  have ha : Ortho ψ A := fun _ hi _ hj =>
    hp _ (mem_filter.mp hi).1 _ (mem_filter.mp hj).1
  trans mix ψ A u w f x
  · symm
    trans mix ψ A m w f x
    · exact sum_congr rfl fun k hk => by simp only [u, if_pos (mem_filter.mp hk).2]
    · refine sum_subset (filter_subset _ _) fun k hk hk' => ?_
      have he : m k = ∅ := not_nonempty_iff_eq_empty.mp
        (fun hne => hk' (mem_filter.mpr ⟨hk,hne⟩))
      simp [he,hw]
  refine Palette.LeafEnergy.combine ha hq hu hn ?_ w f g hf hr
  intro d
  have he : A.filter (fun k => d ∈ u k) = P.filter fun k => d ∈ m k := by
    ext k
    rw [mem_filter,mem_filter,mem_filter]
    by_cases hm : (m k).Nonempty
    · simp [u,hm]
    · simp [not_nonempty_iff_eq_empty.mp hm]
  rw [he]
  exact h d

end RemoveEmpty

variable {V : Type*} [Fintype V] [DecidableEq V]
  (M : Multi V) (L : V → Finset ℕ) (σ : V → ℕ)
  (i : V) (γ : ℕ) {p : Finset ℕ} {a b : ℕ}

local notation "J" => (pinList L i γ)
local notation "X" => {z // z ∈ Ω M.support L}
local notation "Y" => {z // z ∈ Ω M.support J}

def kept (i : V) (A : Finset (Finset V)) := A.filter fun d => i ∉ d

private lemma project_pin (hab : a ≠ b) (hpick : Cube.pick a b = a) (d : Finset V)
    (f : X → ℝ) (g : Y → ℝ) (hf : ∀ x : X, ∀ y : Y, x.val = y.val → f x = g y)
    (x : X) (y : Y) (hxy : x.val = y.val) :
    proj (M.rows L σ) ((M.pairRows L σ {a,b}).filter fun k =>
      d ∈ kept i (M.trees L σ k)) f x = M.one J σ {a,b} d g y := by
  have hd : M.Active J y.val a b d ↔ M.Active L x.val a b d ∧ i ∉ d := by
    rw [hxy, M.active_pinList_iff L i γ hab]
  by_cases hi : i ∈ d
  · rw [M.one_absent J σ hab hpick g y (fun h => (hd.mp h).2 hi)]
    simp [kept,hi,proj]
  have he : ((M.pairRows L σ {a,b}).filter fun k => d ∈ kept i (M.trees L σ k)) =
      ((M.pairRows L σ {a,b}).filter fun k => d ∈ M.trees L σ k) := by
    ext; simp [kept,hi]
  rw [he]
  change M.one L σ {a,b} d f x = _
  by_cases ha : M.Active L x.val a b d
  · have hb := hd.mpr ⟨ha,hi⟩
    obtain ⟨z,he,hv⟩ := M.present L σ (active_valid hab hpick ha) f x ha
    obtain ⟨u,hu,hw⟩ := M.present J σ (active_valid hab hpick hb) g y hb
    have heq : z.val = u.val := by funext j; rw [he,hu,hxy]
    rw [hv,hw,hf z u heq,hf x y hxy]
  · rw [M.one_absent L σ hab hpick f x ha,
        M.one_absent J σ hab hpick g y (fun h => ha (hd.mp h).1)]

theorem pin_action (hp : p.card = 2) (w : V → ℝ) (f : X → ℝ) (g : Y → ℝ)
    (hf : ∀ y, f (M.unpin L i γ y) = g y) (y : Y) :
    M.doubleAction J σ w p g y =
      mix (M.rows L σ) (M.pairRows L σ p) (fun k => kept i (M.trees L σ k))
        (factor w) f (M.unpin L i γ y) := by
  rw [← mix_doubleAction]
  symm
  refine mix_remove_empty (R := fun x : X => fun y : Y => x.val = y.val)
    (M.pair_ortho L σ p) (M.pair_ortho J σ p) (M.trees_nonempty J σ)
    ?_ (factor w) ?_ f g ?_ rfl
  · obtain ⟨a,b,hab,rfl⟩ := card_eq_two.mp hp
    rcases Cube.pick_mem a b with he|he
    · exact fun d => M.project_pin L σ i γ hab he d
    · rw [pair_comm a b]
      exact fun d => M.project_pin L σ i γ hab.symm ((Cube.pick_comm b a).trans he) d
  · simp [factor,chooseMin]
  · exact fun x y he => (congrArg f (show x = M.unpin L i γ y from Subtype.ext he)).trans (hf y)

end

end Endpoint.Multi
