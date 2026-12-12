import Endpoint.TwoLeafGraph
import Endpoint.LeafEnergyOperator

/-! # The pair action after fixing one vertex to a color -/

open Finset ColoringFiveQuarters Endpoint.Pinning Endpoint.Pinning.Cube
open Endpoint.Palette.LeafEnergy Endpoint.Palette.Isolated Endpoint.Palette.Separate
open scoped Classical

namespace Endpoint.Palette.TwoLeaf

noncomputable section

section Spectrum

variable {K S K' S' D : Type*} [Fintype S] [Fintype S'] [DecidableEq K] [DecidableEq K']
    [DecidableEq D] [Fintype D]
    {R : S → S' → Prop} {ψ : K → S → ℝ} {φ : K' → S' → ℝ}
    {P : Finset K} {Q : Finset K'} {m : K → Finset D} {n : K' → Finset D}

private theorem filter_exact {J : Type*} {d : D} {F : Finset D} (hd : d ∈ F)
    (C : Finset J) (u : J → Finset D) :
    (C.filter fun k => d ∈ u k ∧ ∀ j ∈ univ, (j ∈ u k ↔ j ∈ F)) =
      C.filter fun k => u k = F := by
  ext k
  simp only [mem_filter, mem_univ, forall_true_left]
  exact ⟨fun h => ⟨h.1, Finset.ext h.2.2⟩, fun h =>
    ⟨h.1, h.2.symm ▸ hd, fun _ => by rw [h.2]⟩⟩

/-- For a multiplier vanishing on the empty mask, the projections onto
individual marks determine the operator even when all marks can disappear. -/
private theorem combine_zero (hp : Ortho ψ P) (hq : Ortho φ Q)
    (h : ∀ d, Intertwine R ψ φ (P.filter fun k => d ∈ m k) (Q.filter fun k => d ∈ n k))
    (w : Finset D → ℝ) (hw : w ∅ = 0) (f : S → ℝ) (g : S' → ℝ)
    (hf : ∀ x y, R x y → f x = g y) {x : S} {y : S'} (hr : R x y) :
    mix ψ P m w f x = mix φ Q n w g y := by
  rw [mix_eq, mix_eq]
  refine sum_congr rfl fun F _ => ?_
  rcases F.eq_empty_or_nonempty with rfl | ⟨d,hd⟩
  · simp [hw]
  let A := fun U : Finset D => P.filter fun k => d ∈ m k ∧ ∀ j ∈ U, (j ∈ m k ↔ j ∈ F)
  let B := fun U : Finset D => Q.filter fun k => d ∈ n k ∧ ∀ j ∈ U, (j ∈ n k ↔ j ∈ F)
  have ha (U) : Intertwine R ψ φ (A U) (B U) := by
    induction U using Finset.induction_on with
    | empty => simpa [A,B] using h d
    | @insert a U _ ih =>
      convert tighten hp hq h (filter_subset _ _) (filter_subset _ _) ih a (a ∈ F) using 1 <;>
        ext k <;> simp [A,B,and_comm,and_left_comm]
  rw [← filter_exact hd P m, ← filter_exact hd Q n]
  exact congrArg (· * w F) (ha univ f g hf x y hr)

end Spectrum

variable {V : Type*} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj] {L : V → Finset ℕ}
  {s : Finset V} {σ : V → ℕ} {T p : Finset ℕ} {e : V → Option ℕ}
  {i : V} {γ a b : ℕ} {d : Finset V}

local notation "W" => B G L s σ
local notation "S" => {x // x ∈ pinned G L s σ}
local notation "Q" => B G (pinList L i γ) s σ
local notation "Y" => {x // x ∈ pinned G (pinList L i γ) s σ}

/-- Marks that survive pinning a site. -/
def keep (i : V) (F : Finset (Finset V)) := F.filter fun d => i ∉ d

private lemma valid_mark (hab : a ≠ b) (hpick : pick a b = a) {x : V → ℕ}
    (hd : Active G L s x a b d) : Valid L a b := by
  obtain ⟨j,hj⟩ := hd.ne
  obtain ⟨_,ha,hb⟩ := hd.2.2.1 j hj
  exact ⟨hab,hpick,mem_biUnion.mpr ⟨j,mem_univ _,ha⟩,mem_biUnion.mpr ⟨j,mem_univ _,hb⟩⟩

private lemma absent_mark (hab : a ≠ b) (hpick : pick a b = a)
    (f : S → ℝ) (x : S) (hd : ¬ Active G L s x.val a b d) : one {a,b} d f x = 0 := by
  by_cases h : Valid L a b
  · exact absent h f x hd
  have he : pairRows G L s σ {a,b} = ∅ := by
    refine eq_empty_iff_forall_notMem.mpr fun k hk => h ?_
    have hm := (mem_filter.mp hk).2
    have hh := is_home (G := G) (L := L) (s := s) (σ := σ) k.1
    have hs : ({a,b} : Finset ℕ) ⊆ univ.biUnion L := by
      rw [← hm]
      exact insert_subset hh.2.2.1 (singleton_subset_iff.mpr hh.2.2.2)
    exact ⟨hab,hpick,hs (by simp),hs (by simp)⟩
  simp [one,proj,he]

private lemma project_pin (hab : a ≠ b) (hpick : pick a b = a)
    (hp : ({a,b} : Finset ℕ) ⊆ T) (d : Finset V) (f : S → ℝ) (g : Y → ℝ)
    (hf : ∀ x y, extKey s T x.val = e ∧ x.val = y.val → f x = g y)
    (x : S) (y : Y) (hxy : extKey s T x.val = e ∧ x.val = y.val) :
    proj (Walsh.rows W) ((pairRows G L s σ {a,b}).filter fun k =>
      d ∈ keep i (Walsh.trees W k)) f x = one {a,b} d g y := by
  have hd : Active G (pinList L i γ) s y.val a b d ↔ Active G L s x.val a b d ∧ i ∉ d := by
    rw [hxy.2, active_pinList hab]
  by_cases hi : i ∈ d
  · rw [absent_mark hab hpick g y (fun h => (hd.mp h).2 hi)]
    simp [keep,hi,proj]
  have he : ((pairRows G L s σ {a,b}).filter fun k => d ∈ keep i (Walsh.trees W k)) =
      ((pairRows G L s σ {a,b}).filter fun k => d ∈ Walsh.trees W k) := by
    ext; simp [keep,hi]
  rw [he]
  change one {a,b} d f x = _
  by_cases ha : Active G L s x.val a b d
  · have hb := hd.mpr ⟨ha,hi⟩
    obtain ⟨z,hz,he,hv⟩ := present (valid_mark hab hpick ha) hp f x ha
    obtain ⟨u,_,hu,hw⟩ := present (valid_mark hab hpick hb) hp g y hb
    have heq : z.val = u.val := by funext j; rw [he,hu,hxy.2]
    rw [hv,hw,hf z u ⟨hz.trans hxy.1,heq⟩,hf x y hxy]
  · rw [absent_mark hab hpick f x ha,absent_mark hab hpick g y (fun h => ha (hd.mp h).1)]

/-- The pinned action is the original Walsh expansion with the component
through the pinned vertex omitted when computing each multiplier. -/
theorem pin_action (hp : p ∈ T.powersetCard 2) (w : V → ℝ) (f : S → ℝ) (g : Y → ℝ)
    (hf : ∀ x : S, ∀ y : Y, extKey s T x.val = e ∧ x.val = y.val → f x = g y)
    {x : S} {y : Y} (hxy : extKey s T x.val = e ∧ x.val = y.val) :
    action G (pinList L i γ) s σ (mass G (pinList L i γ) s σ w) g p y =
      mix (Walsh.rows W) (pairRows G L s σ p) (fun k => keep i (Walsh.trees W k))
        (factor w) f x := by
  symm
  trans mix (Walsh.rows Q) (pairRows G (pinList L i γ) s σ p) (Walsh.trees Q) (factor w) g y
  · refine combine_zero (R := fun x y => extKey s T x.val = e ∧ x.val = y.val)
      (pair_ortho p) (pair_ortho p) ?_ (factor w) ?_ f g hf hxy
    · obtain ⟨hsub,h2⟩ := mem_powersetCard.mp hp
      obtain ⟨a,b,hab,rfl⟩ := card_eq_two.mp h2
      rcases pick_mem a b with he|he
      · exact fun d => project_pin hab he hsub d
      · rw [pair_comm a b] at hsub ⊢
        exact fun d => project_pin hab.symm ((pick_comm b a).trans he) hsub d
    · simp [factor,chooseMin]
  · unfold mix pairRows action Forest.slow
    exact sum_congr rfl fun k _ => by rw [tree_factor, div_eq_mul_inv]

end

end Endpoint.Palette.TwoLeaf
