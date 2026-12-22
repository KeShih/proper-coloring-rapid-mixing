import Endpoint.LastReduction

/-! # Combining separate thresholds for multiplicity and the terminal law -/

open Finset ColoringFiveQuarters Endpoint.Geometry Endpoint.History Endpoint.Order
open scoped Classical
noncomputable section

namespace Endpoint

universe u
open PaletteFloor

def CrowdingBound (t η a : ℝ) : Prop :=
  ∀ r : ℕ, ∃ K J : ℕ, ∀ (V : Type u) [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (q : ℕ),
    (∀ v, G.degree v + 2 ≤ q) →
    (K : ℝ) * Real.log (Fintype.card V + (1 : ℝ)) ≤ q → q ≤ 2 * Fintype.card V →
    ∀ (I : Finset V), Joint G q t η I →
    ∀ f : (V → ℕ) → ℝ, finNormSq (Ω G (unifList q)) f = 1 →
    finInner (Ω G (unifList q)) f (Lop G (unifList q) f) ≤
      1 / ((Fintype.card V : ℝ) + 1)^J →
    finE (Ω G (unifList q)) (exception (crowded G q (leftover G q t η I) a) f) ≤
      1 / ((Fintype.card V : ℝ) + 1)^r

def TerminalComparison {a ζ : ℝ} (s : ScheduleParams a ζ) (t η : ℝ) : Prop :=
  ∀ D : ℕ, ∃ B M J : ℕ,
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
        ∃ (d : Fin q) (h : ∀ i, G.degree i < Fintype.card (Fin q)),
          Nonempty (TerminalData G q f
            ((Frame.initial G h).acceptedProfile d j (fun x => f (Fin.val ∘ x))
              (a*q) H (s.p*q) (s.steps q (Fintype.card ↥S))) s.k₀ D B)

theorem join_inputs {t η ζ a : ℝ} {s : ScheduleParams a ζ}
    (hc : CrowdingBound.{u} t η a) (hp : TerminalComparison.{u} s t η) :
    LastInputs.{u} s t η := by
  intro d
  obtain ⟨B,M,J,hMJ⟩ := hp d
  refine ⟨B, ?_⟩
  intro r
  obtain ⟨K,L,hKL⟩ := hc r
  refine ⟨M+K,J+L,?_⟩
  intro W _ _ _ G _ q hdeg hlo hhi I hI f h0 hn he
  let N := (Fintype.card W : ℝ)+1
  have hN : 1 ≤ N := le_add_of_nonneg_left (Nat.cast_nonneg _)
  have hlog (i : ℕ) (hi : i ≤ M+K) : i * Real.log N ≤ q :=
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hi) (Real.log_nonneg hN)).trans hlo
  have hener (i : ℕ) (hi : i ≤ J+L) :
      finInner (Ω G (unifList q)) f (Lop G (unifList q) f) ≤ 1 / N ^ i :=
    he.trans (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ hN hi))
  exact ⟨hKL W G q hdeg (hlog K (by omega)) hhi I hI f hn (hener L (by omega)),
    hMJ W G q hdeg (hlog M (by omega)) hhi I hI f h0 hn (hener J (by omega))⟩

theorem endpoint_of_terminal_comparison {t η ζ : ℝ}
    (hη : 0 < η) (hη' : η ≤ coarse) (ht : 0 < t) (hta : t ≤ η/100)
    (hz : ζ ≤ 1/10)
    (hc : ∀ a : ℝ, 0 < a → CrowdingBound.{u} t η a)
    (hp : ∀ α : ℝ, 0 < α → ∃ a : ℝ, 2000*a ≤ α ∧
      ∃ s : ScheduleParams a ζ, TerminalComparison.{u} s t η) : Statement.{u} := by
  apply endpoint_of_last_inputs hη hη' ht hta hz
  intro α hα
  obtain ⟨a,ha,s,hs⟩ := hp α hα
  exact ⟨a,ha,s,join_inputs (hc a s.a_pos) hs⟩

end Endpoint
