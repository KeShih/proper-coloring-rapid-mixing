import Proofs.Binary
import Proofs.BitPadding

/-! Theorem C stated directly with Mathlib's maximum degree and the number of
maps that assign distinct colors to adjacent vertices. The programs and both
polynomial budgets precede the graph, the palette and the error parameters. -/

set_option autoImplicit false
noncomputable section
open scoped Classical
open Finset

namespace Forest

theorem ordinary_card (n : ℕ) (G : SimpleGraph (Fin n)) (q : ℕ) :
    ordinary.Z ⟨⟨n, G⟩, q⟩ =
    ((univ.filter (fun x : Fin n → Fin q =>
      ∀ i j, G.Adj i j → x i ≠ x j)).card : ℚ) := by
  change (∑ x : Fin n → Fin q, (0 : ℚ) ^ mono G x) = _
  rw [← sum_boole]
  refine sum_congr rfl fun x _ => ?_
  have iff : mono G x = 0 ↔ ∀ i j, G.Adj i j → x i ≠ x j := by
    rw [mono, card_eq_zero]
    constructor
    · intro he i j hij h
      have aux : ∀ a b, a < b → G.Adj a b → x a = x b → False := by
        intro a b hab he' hx
        have hin : (a, b) ∈ (edges G).filter (fun e => x e.1 = x e.2) :=
          mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hab, he'⟩, hx⟩
        rw [he] at hin
        exact notMem_empty _ hin
      rcases lt_or_gt_of_ne hij.ne with hlt | hgt
      · exact aux i j hlt hij h
      · exact aux j i hgt hij.symm h.symm
    · intro h
      refine eq_empty_iff_forall_notMem.mpr fun e he => ?_
      obtain ⟨he', hx⟩ := mem_filter.mp he
      exact h e.1 e.2 (mem_filter.mp he').2.2 hx
  by_cases h : mono G x = 0
  · rw [if_pos (iff.mp h), h, pow_zero]
  · simp [zero_pow h, mt iff.mpr h]

namespace Solutions

/-- Every tape of the full time budget halts and tests zero exactly.
The probability of relative error at most ε is at least 1 − δ. Empty graphs and
empty palettes are allowed. -/
theorem theoremC :
    ∃ (D M : Bit.Program) (B₀ B : Bit.Budget),
    ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (q : ℕ), G.maxDegree ≤ q →
    let z : ℚ := (univ.filter (fun x : Fin n → Fin q =>
      ∀ i j, G.Adj i j → x i ≠ x j)).card
    let w := Bit.frame (Bit.graph G) ++ Bit.nat q
    D.run (B₀.atSize w.length) w = some [decide (z = 0)] ∧
    ∀ ε δ : ℚ, 0 < ε → ε < 1 → 0 < δ → δ < 1 →
    let u := randInput w ε δ
    let t := B.atSize (u.length + ⌈1 / ε⌉₊ + ⌈Real.log (1 / (δ : ℝ))⌉₊)
    (∀ a : Bit.Tape t, ∃ y : ℚ, M.run t u (List.ofFn a) = some (Bit.rat y) ∧
        0 ≤ y ∧ (y = 0 ↔ z = 0)) ∧
    1 - (δ : ℝ) ≤ Bit.chance (fun a : Bit.Tape t => ∃ y : ℚ,
        M.run t u (List.ofFn a) = some (Bit.rat y) ∧ |y - z| ≤ ε * z) := by
  obtain ⟨⟨D, B₀, hd⟩, ⟨M, B, hm⟩⟩ := binary
  refine ⟨D, M, B₀, B, fun n G q hq => ?_⟩
  have hg : degMax G ≤ q := by
    refine Finset.sup_le_iff.mpr fun i _ => ?_
    have hn : nbr G i = G.neighborFinset i := by ext j; simp [nbr]
    rw [hn, G.card_neighborFinset_eq_degree]
    exact (G.degree_le_maxDegree i).trans hq
  let g : PaletteInput := ⟨⟨n, G⟩, q⟩
  dsimp only
  rw [← ordinary_card n G q]
  refine ⟨hd g hg, fun ε δ he he' hδ hδ' => ?_⟩
  obtain ⟨b, hb, _, h⟩ := hm g hg ε δ ⟨he, he'⟩ ⟨hδ, hδ'⟩
  obtain ⟨hy, hprob⟩ := estimate_pad hb h
  refine ⟨fun a => ?_, hprob⟩
  obtain ⟨y, hrun, hn, hz⟩ := hy a
  exact ⟨y, hrun, hn, hz rfl⟩

end Solutions
end Forest
