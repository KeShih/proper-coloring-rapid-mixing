import Endpoint.RevealGeometry
import Endpoint.ErrScoreSchedule

/-! # Two estimates on the same pair of nested partitions -/

open Finset ColoringFiveQuarters Endpoint.Geometry Endpoint.History Endpoint.Order
open scoped Classical
noncomputable section

namespace Endpoint

universe u

open PaletteFloor

def crowded {W : Type u} [Fintype W] [DecidableEq W] (G : SimpleGraph W)
    [DecidableRel G.Adj] (q : ℕ) (S : Finset W) (a : ℝ) (x : W → ℕ) : Prop :=
  ∃ v ∈ S, ∃ c ∈ range q,
    a * q < ((G.neighborFinset v).filter (fun w => x w = c)).card

section Fixed

variable {W : Type u} [Fintype W] [DecidableEq W] (G : SimpleGraph W)
  [DecidableRel G.Adj] {q : ℕ} (h : ∀ i, G.degree i < Fintype.card (Fin q))
  (S : Finset W) (α a : ℝ)

def exceptions (q : ℕ) (x : W → Fin q) : Prop :=
  lowEvent G q S (α*q) (Fin.val ∘ x) ∨ crowded G q S a (Fin.val ∘ x)

local notation "A" => (Frame.initial G h)
local notation "j" => (Function.Embedding.subtype (· ∈ S))

theorem exceptions_cover :
    ∀ σ ∈ (A).space, ∀ i, i ∈ Set.range j →
      (availCard (A).graph (A).palette σ i : ℝ) < α * q ∨
        (∃ c : Fin q, a*q < ((G.neighborFinset i).filter (fun k => σ k = c)).card) →
      exceptions G S α a q σ := by
  rintro σ _ _ ⟨i,rfl⟩ (he|⟨c,hc⟩)
  · rw [Frame.initial_availCard] at he
    exact Or.inl ⟨i.val,i.property,he.le⟩
  · right
    refine ⟨i.val,i.property,c.val,mem_range.mpr c.isLt,?_⟩
    have eq : (G.neighborFinset i.val).filter (fun x => (Fin.val ∘ σ) x = c.val) =
        (G.neighborFinset i.val).filter (fun x => σ x = c) := by
      ext k
      simp only [mem_filter, Function.comp_apply, Fin.val_inj]
    rw [eq]
    exact hc

theorem exceptions_bound (f : (W → ℕ) → ℝ) {r : ℕ}
    (h₁ : finE (Ω G (unifList q)) (exception (lowEvent G q S (α*q)) f) ≤
      1 / ((Fintype.card W : ℝ) + 1) ^ (r+1))
    (h₂ : finE (Ω G (unifList q)) (exception (crowded G q S a) f) ≤
      1 / ((Fintype.card W : ℝ) + 1) ^ (r+1)) [Nonempty W] :
    finE (A).space (exception (exceptions G S α a q) (fun x => f (Fin.val ∘ x))) ≤
      1 / ((Fintype.card W : ℝ) + 1) ^ r := by
  rw [← Frame.initial_finE G h] at h₁ h₂
  have hn : 1 ≤ (Fintype.card W : ℝ) := by exact_mod_cast Fintype.card_pos
  refine le_trans ?_ (le_trans (add_le_add h₁ h₂) ?_)
  · rw [← finE_add]
    apply finE_mono
    intro σ _
    by_cases he : lowEvent G q S (α*q) (Fin.val ∘ σ) <;>
      by_cases hc : crowded G q S a (Fin.val ∘ σ) <;>
        simp [exceptions,exception,he,hc,sq_nonneg]
  · rw [pow_succ]
    field_simp
    linarith

end Fixed

/-- Uniform over the graph, the palette, the partition, and the test.
The exponent of the terminal comparison precedes the reveal precision. -/
def LastInputs {a ζ : ℝ} (s : ScheduleParams a ζ) (t η : ℝ) : Prop :=
  ∀ D : ℕ, ∃ B : ℕ, ∀ r : ℕ, ∃ M J : ℕ,
    ∀ (W : Type u) [Fintype W] [DecidableEq W] [Nonempty W]
      (G : SimpleGraph W) [DecidableRel G.Adj] (q : ℕ),
      (∀ v, G.degree v + 2 ≤ q) →
      M * Real.log ((Fintype.card W : ℝ) + 1) ≤ q →
      q ≤ 2 * Fintype.card W →
      ∀ I, Joint G q t η I →
      ∀ f : (W → ℕ) → ℝ, finE (Ω G (unifList q)) f = 0 →
        finNormSq (Ω G (unifList q)) f = 1 →
        finInner (Ω G (unifList q)) f (Lop G (unifList q) f) ≤
          1 / (((Fintype.card W : ℝ) + 1) ^ J) →
        let S := leftover G q t η I
        let H := candidates (q := q) G S ζ
        let j := Function.Embedding.subtype (· ∈ S)
        finE (Ω G (unifList q)) (exception (crowded G q S a) f) ≤
          1 / ((Fintype.card W : ℝ) + 1)^r ∧
        ∃ (d : Fin q) (h : ∀ i, G.degree i < Fintype.card (Fin q)),
          Nonempty (TerminalData G q f
            ((Frame.initial G h).acceptedProfile d j (fun x => f (Fin.val ∘ x))
              (a*q) H (s.p*q) (s.steps q (Fintype.card ↥S))) s.k₀ D B)

end Endpoint
