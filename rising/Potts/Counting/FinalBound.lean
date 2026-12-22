import Potts.Counting.FinalAlgo

/-! # The polynomial bit budget of the final algorithm

With `N = n + m + p + 2` (`sizeN`), every sub-estimate reads at most
`2²¹³ N⁷⁶ ε⁻²⁶ (log(1/δ) + 1)` fair bits (`subLen_le`), and there are at most
`(n+1)(m+1) ≤ N²` sub-estimates (`card_Sub_le`), so the whole tape has at
most `2²⁵⁶ N⁸⁰ ε⁻³² (log(1/δ) + 1)` bits (`finalLen_le`). No quantity depends
on the size of the rationals `β e`: the blank activities `λ_R, λ_c` depend
only on `n, m, ε` (COUNT.md §4), unlike the `b`-dependent activity of
COUNT.md §2, which the peeling construction avoids.

The exponents are crude (`log x ≤ x`, `D < 2^D`), chosen for an easy proof.
-/

open Finset Potts.Counting

set_option linter.unusedSectionVars false

namespace Potts.Final

noncomputable section

/-- The size parameter `N = n + m + p + 2`. -/
def sizeN {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (p : ℕ) : ℝ :=
  Fintype.card V + G.edgeFinset.card + p + 2

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {A : V → Finset ℕ} {p : ℕ} {β : Sym2 V → ℚ} {ε δ : ℚ}

/-! ### Sizes of the sub-instances -/

/-- Proof: `Counting.card_rem_le`. (S) -/
theorem card_RP_le : Fintype.card (RP G A β ε) ≤ Fintype.card V := by
  exact card_rem_le

/-- Proof: `Sym2.map Subtype.val` is injective and maps remainder edges to edges
of `G` (`Finset.card_le_card_of_injOn`). (S) -/
theorem remGraph_card_edges_le :
    (remGraph G (betaR β) (etaR G ε) A).edgeFinset.card ≤ G.edgeFinset.card := by
  refine card_le_card_of_injOn (Sym2.map Subtype.val) (by
    intro e he
    induction e using Sym2.ind with
    | _ u v =>
      have h : G.Adj u.1 v.1 := (SimpleGraph.mem_edgeSet (remGraph G (betaR β) (etaR G ε) A)).1
        (SimpleGraph.mem_edgeFinset.1 he)
      rw [Sym2.map_mk]
      exact SimpleGraph.mem_edgeFinset.2 h) (Sym2.map.injective Subtype.val_injective).injOn

/-- Proof: `card_supp_le` and `Fintype.card_subtype_le`. (S) -/
theorem card_comp_le (c : TComp G A β ε) : Fintype.card c ≤ Fintype.card V := by
  exact (card_supp_le c).trans (Fintype.card_le_of_injective Subtype.val Subtype.val_injective)

/-- Proof: `compGraph_card_edges_le`, then the retained tight graph injects into
`G.edgeFinset` by `Sym2.map Subtype.val`. (S) -/
theorem cGraph_card_edges_le (c : TComp G A β ε) :
    c.toSimpleGraph.edgeFinset.card ≤ G.edgeFinset.card := by
  refine (compGraph_card_edges_le c).trans ?_
  refine card_le_card_of_injOn (Sym2.map Subtype.val) (by
    intro e he
    induction e using Sym2.ind with
    | _ u v =>
      have h : (retainedGraph G (betaR β) (etaR G ε) A).Adj u.1 v.1 :=
        (SimpleGraph.mem_edgeSet (tG G A β ε)).1 (SimpleGraph.mem_edgeFinset.1 he)
      rw [Sym2.map_mk]
      exact SimpleGraph.mem_edgeFinset.2 h.1) (Sym2.map.injective Subtype.val_injective).injOn

/-- Proof: `peelGraph ≤ c.toSimpleGraph` (`SimpleGraph.edgeFinset_mono`,
`SimpleGraph.deleteEdges_le`) and `cGraph_card_edges_le`. (S) -/
theorem peelGraph_card_edges_le (c : TComp G A β ε) (j : Fin c.toSimpleGraph.edgeFinset.card) :
    (peelGraph c.toSimpleGraph j).edgeFinset.card ≤ G.edgeFinset.card := by
  have hle : peelGraph c.toSimpleGraph j ≤ c.toSimpleGraph := SimpleGraph.deleteEdges_le _
  exact (card_le_card (SimpleGraph.edgeFinset_mono hle)).trans (cGraph_card_edges_le c)

/-- At most `(n + 1)(m + 1)` sub-estimates.
Proof: `Fintype.card_option`, `Fintype.card_sigma`, `Fintype.card_option`,
`Fintype.card_fin`: `|Sub| = 1 + Σ_c (1 + |E(c)|)`; each summand is at most
`1 + m` (`cGraph_card_edges_le`) and there are at most `n` components
(`card_TComp_le`), so `|Sub| ≤ 1 + n (m + 1) ≤ (n + 1)(m + 1)`. (S) -/
theorem card_Sub_le :
    Fintype.card (Sub G A β ε) ≤ (Fintype.card V + 1) * (G.edgeFinset.card + 1) := by
  rw [Fintype.card_option, Fintype.card_sigma]
  simp only [Fintype.card_option, Fintype.card_fin]
  have h1 : ∑ c : TComp G A β ε, (c.toSimpleGraph.edgeFinset.card + 1) ≤
      ∑ _c : TComp G A β ε, (G.edgeFinset.card + 1) :=
    sum_le_sum fun c _ => by have := cGraph_card_edges_le c; omega
  rw [sum_const, card_univ, smul_eq_mul] at h1
  have h2 := card_TComp_le (G := G) (A := A) (β := β) (ε := ε)
  nlinarith

/-! ### Inverse parameters -/

/-- `1/λ_R ≤ 2²² N⁷ ε⁻³` (`N = sizeN G p`).
Proof: `1/λ_R = 8 (K_R + 1)/τ = 32 (n+1)(K_R + 1)/ε` with
`K_R = n_R(n_R+1)/η² = n_R(n_R+1)(256 (m+n+1))²/ε²`; `n_R ≤ n` (`card_RP_le`)
gives `K_R ≤ 2¹⁶ N⁴ ε⁻²`, `K_R + 1 ≤ 2¹⁷ N⁴ ε⁻²`, so
`1/λ_R ≤ 32 N · 2¹⁷ N⁴ ε⁻³ = 2²² N⁵ ε⁻³ ≤ 2²² N⁷ ε⁻³` (`N ≥ 1`; the stated
exponent `7` is the common bound shared with `inv_lamC_le`). (S) -/
theorem inv_lamR_le (hε : 0 < ε) (hε1 : ε < 1) :
    1 / (lamR G A β ε : ℝ) ≤ 2 ^ 22 * sizeN G p ^ 7 * (1 / (ε : ℝ)) ^ 3 := by
  have hε0 : (0 : ℝ) < ε := by exact_mod_cast hε
  have hε1' : (ε : ℝ) < 1 := by exact_mod_cast hε1
  have hN0 : (0 : ℝ) ≤ Fintype.card V := Nat.cast_nonneg _
  have hm0 : (0 : ℝ) ≤ G.edgeFinset.card := Nat.cast_nonneg _
  have hp0 : (0 : ℝ) ≤ p := Nat.cast_nonneg _
  have hn : (Fintype.card V : ℝ) + 1 ≤ sizeN G p := by unfold sizeN; linarith
  have hmn : (G.edgeFinset.card : ℝ) + Fintype.card V + 1 ≤ sizeN G p := by unfold sizeN; linarith
  have hN1 : (1 : ℝ) ≤ sizeN G p := by unfold sizeN; linarith
  have hnR : (Fintype.card (RP G A β ε) : ℝ) ≤ Fintype.card V := by exact_mod_cast card_RP_le
  have hnR0 : (0 : ℝ) ≤ Fintype.card (RP G A β ε) := Nat.cast_nonneg _
  have hE : (1 : ℝ) ≤ 1 / (ε : ℝ) := by rw [le_div_iff₀ hε0]; linarith
  have hinv : 1 / (lamR G A β ε : ℝ) = 32 * ((Fintype.card V : ℝ) + 1) * (1 / (ε : ℝ)) *
      ((Fintype.card (RP G A β ε) : ℝ) * ((Fintype.card (RP G A β ε) : ℝ) + 1) *
        (256 * ((G.edgeFinset.card : ℝ) + Fintype.card V + 1)) ^ 2 * (1 / (ε : ℝ)) ^ 2 + 1) := by
    unfold lamR tauQ etaQ
    push_cast
    field_simp
    ring
  rw [hinv]
  set E : ℝ := 1 / (ε : ℝ) with hEdef
  set N : ℝ := sizeN G p with hNdef
  have h1 : (Fintype.card (RP G A β ε) : ℝ) * ((Fintype.card (RP G A β ε) : ℝ) + 1) ≤ N ^ 2 := by
    have : (Fintype.card (RP G A β ε) : ℝ) + 1 ≤ N := by linarith
    nlinarith
  have h2 : (256 * ((G.edgeFinset.card : ℝ) + Fintype.card V + 1)) ^ 2 ≤ 2 ^ 16 * N ^ 2 := by
    have h0 : (0 : ℝ) ≤ (G.edgeFinset.card : ℝ) + Fintype.card V + 1 := by positivity
    have := pow_le_pow_left₀ (mul_nonneg (by norm_num : (0 : ℝ) ≤ 256) h0)
      (mul_le_mul_of_nonneg_left hmn (by norm_num : (0 : ℝ) ≤ 256)) 2
    nlinarith
  have h3 : (Fintype.card (RP G A β ε) : ℝ) * ((Fintype.card (RP G A β ε) : ℝ) + 1) *
      (256 * ((G.edgeFinset.card : ℝ) + Fintype.card V + 1)) ^ 2 * E ^ 2 + 1 ≤
        2 ^ 17 * N ^ 4 * E ^ 2 := by
    have hprod := mul_le_mul h1 h2 (by positivity) (by positivity)
    have hE2 : (1 : ℝ) ≤ E ^ 2 := one_le_pow₀ hE
    have hN4 : (1 : ℝ) ≤ N ^ 4 := one_le_pow₀ hN1
    have hE20 : (0 : ℝ) ≤ E ^ 2 := by positivity
    have : (Fintype.card (RP G A β ε) : ℝ) * ((Fintype.card (RP G A β ε) : ℝ) + 1) *
        (256 * ((G.edgeFinset.card : ℝ) + Fintype.card V + 1)) ^ 2 * E ^ 2 ≤
          2 ^ 16 * N ^ 4 * E ^ 2 := by
      calc _ ≤ (N ^ 2 * (2 ^ 16 * N ^ 2)) * E ^ 2 := mul_le_mul_of_nonneg_right hprod hE20
        _ = 2 ^ 16 * N ^ 4 * E ^ 2 := by ring
    nlinarith
  have hE0 : (0 : ℝ) ≤ E := by linarith
  calc 32 * ((Fintype.card V : ℝ) + 1) * E *
        ((Fintype.card (RP G A β ε) : ℝ) * ((Fintype.card (RP G A β ε) : ℝ) + 1) *
          (256 * ((G.edgeFinset.card : ℝ) + Fintype.card V + 1)) ^ 2 * E ^ 2 + 1)
      ≤ 32 * N * E * (2 ^ 17 * N ^ 4 * E ^ 2) := by gcongr
    _ = 2 ^ 22 * N ^ 5 * E ^ 3 := by ring
    _ ≤ 2 ^ 22 * N ^ 7 * E ^ 3 := by
        gcongr
        norm_num

/-- `1/λ_c ≤ 2²² N⁷ ε⁻³`.
Proof: `1/λ_c = 800 (n_c+1)⁶ · 4 (n+1)/ε ≤ 3200 N⁷ / ε` (`card_comp_le`). (S) -/
theorem inv_lamC_le (hε : 0 < ε) (hε1 : ε < 1) (c : TComp G A β ε) :
    1 / (lamC G A β ε c : ℝ) ≤ 2 ^ 22 * sizeN G p ^ 7 * (1 / (ε : ℝ)) ^ 3 := by
  have hε0 : (0 : ℝ) < ε := by exact_mod_cast hε
  have hε1' : (ε : ℝ) < 1 := by exact_mod_cast hε1
  have hN0 : (0 : ℝ) ≤ Fintype.card V := Nat.cast_nonneg _
  have hm0 : (0 : ℝ) ≤ G.edgeFinset.card := Nat.cast_nonneg _
  have hp0 : (0 : ℝ) ≤ p := Nat.cast_nonneg _
  have hn : (Fintype.card V : ℝ) + 1 ≤ sizeN G p := by unfold sizeN; linarith
  have hN1 : (1 : ℝ) ≤ sizeN G p := by unfold sizeN; linarith
  have hc : (Fintype.card c : ℝ) + 1 ≤ sizeN G p := by
    have : (Fintype.card c : ℝ) ≤ Fintype.card V := by exact_mod_cast card_comp_le c
    linarith
  have hlam : (lamC G A β ε c : ℝ) =
      ε / (3200 * ((Fintype.card c : ℝ) + 1) ^ 6 * ((Fintype.card V : ℝ) + 1)) := by
    unfold lamC tauQ Potts.Rotor.rotorK
    push_cast
    field_simp
    ring
  rw [hlam, one_div_div]
  have hE : (1 : ℝ) ≤ 1 / (ε : ℝ) := by rw [le_div_iff₀ hε0]; linarith
  have hc0 : (0 : ℝ) ≤ (Fintype.card c : ℝ) + 1 := by positivity
  calc 3200 * ((Fintype.card c : ℝ) + 1) ^ 6 * ((Fintype.card V : ℝ) + 1) / ε
      ≤ 3200 * sizeN G p ^ 6 * sizeN G p / ε := by gcongr
    _ = 3200 * sizeN G p ^ 7 * (1 / (ε : ℝ)) ^ 1 := by ring
    _ ≤ 2 ^ 22 * sizeN G p ^ 7 * (1 / (ε : ℝ)) ^ 3 := by
        gcongr
        · norm_num
        · norm_num

/-- `1/ε' = 32 (n+1)/ε ≤ 2⁵ N ε⁻¹`. Proof: unfold `accQ`, `tauQ`. (S) -/
theorem inv_accQ_le (hε : 0 < ε) :
    1 / (accQ V ε : ℝ) ≤ 2 ^ 5 * sizeN G p * (1 / (ε : ℝ)) := by
  have hε0 : (0 : ℝ) < ε := by exact_mod_cast hε
  have hN0 : (0 : ℝ) ≤ Fintype.card V := Nat.cast_nonneg _
  have hm0 : (0 : ℝ) ≤ G.edgeFinset.card := Nat.cast_nonneg _
  have hp0 : (0 : ℝ) ≤ p := Nat.cast_nonneg _
  have hn : (Fintype.card V : ℝ) + 1 ≤ sizeN G p := by unfold sizeN; linarith
  have hN1 : (1 : ℝ) ≤ sizeN G p := by unfold sizeN; linarith
  have hacc : (accQ V ε : ℝ) = ε / (32 * ((Fintype.card V : ℝ) + 1)) := by
    unfold accQ tauQ
    push_cast
    field_simp
    norm_num
  rw [hacc, one_div_div]
  calc 32 * ((Fintype.card V : ℝ) + 1) / ε ≤ 32 * sizeN G p / ε := by gcongr
    _ = 2 ^ 5 * sizeN G p * (1 / (ε : ℝ)) := by ring

/-- `8 log(1/δ') + 3 ≤ 11 N² (log(1/δ) + 1)`.
Proof: `log(1/δ') = log |Sub| + log(1/δ)` (`Real.log_mul`, `Real.log_div`),
`log |Sub| ≤ |Sub| ≤ (n+1)(m+1) ≤ N²` (`Real.log_le_sub_one_of_pos`,
`card_Sub_le`), `log(1/δ) ≥ 0`, `N ≥ 2`. (S) -/
theorem log_inv_failQ_le (hδ : 0 < δ) (hδ1 : δ < 1) :
    8 * Real.log (1 / (failQ G A β ε δ : ℝ)) + 3 ≤
      11 * sizeN G p ^ 2 * (Real.log (1 / (δ : ℝ)) + 1) := by
  have hδ0 : (0 : ℝ) < δ := by exact_mod_cast hδ
  have hδ1' : (δ : ℝ) < 1 := by exact_mod_cast hδ1
  have hS1 : (1 : ℝ) ≤ Fintype.card (Sub G A β ε) := by exact_mod_cast Fintype.card_pos
  have hS : (Fintype.card (Sub G A β ε) : ℝ) ≤ sizeN G p ^ 2 := by
    have h := card_Sub_le (G := G) (A := A) (β := β) (ε := ε)
    have h' : (Fintype.card (Sub G A β ε) : ℝ) ≤
        ((Fintype.card V : ℝ) + 1) * ((G.edgeFinset.card : ℝ) + 1) := by exact_mod_cast h
    refine h'.trans ?_
    unfold sizeN
    have := Nat.cast_nonneg (α := ℝ) (Fintype.card V)
    have := Nat.cast_nonneg (α := ℝ) G.edgeFinset.card
    have := Nat.cast_nonneg (α := ℝ) p
    nlinarith
  have hf : (failQ G A β ε δ : ℝ) = δ / Fintype.card (Sub G A β ε) := by
    unfold failQ
    push_cast
    ring
  rw [hf, one_div_div, Real.log_div (by positivity) hδ0.ne']
  have hlogS : Real.log (Fintype.card (Sub G A β ε)) ≤ Fintype.card (Sub G A β ε) - 1 :=
    Real.log_le_sub_one_of_pos (by linarith)
  have hL : Real.log (1 / (δ : ℝ)) = -Real.log δ := by rw [one_div, Real.log_inv]
  have hL0 : 0 ≤ -Real.log (δ : ℝ) := by
    rw [← hL]
    exact Real.log_nonneg (by rw [le_div_iff₀ hδ0]; linarith)
  rw [hL]
  have hM : (1 : ℝ) ≤ sizeN G p ^ 2 := le_trans hS1 hS
  nlinarith [mul_le_mul_of_nonneg_right hM hL0]

/-! ### The budget -/

/-- **Bits of one sub-estimate.**
Proof: by cases on `s`, `estLen_le` (with `lamR_pos_le`, `lamC_pos_le`,
`tauQ_pos_le`, `failQ_pos_le`), the size bounds above (the base
`n_s + m_s + p + 2 ≤ N`), `inv_lamR_le`/`inv_lamC_le`, `inv_accQ_le`,
`log_inv_failQ_le`, and `2³⁰ · 11 · 2¹⁵⁴ · 2²⁵ ≤ 2²¹³` (`gcongr`, `ring_nf`). (M) -/
theorem subLen_le (hε : 0 < ε) (hε1 : ε < 1) (hδ : 0 < δ) (hδ1 : δ < 1) (s : Sub G A β ε) :
    (subLen G A p β ε δ s : ℝ) ≤
      2 ^ 213 * sizeN G p ^ 76 * (1 / (ε : ℝ)) ^ 26 * (Real.log (1 / (δ : ℝ)) + 1) := by
  have hε0 : (0 : ℝ) < ε := by exact_mod_cast hε
  have hε1' : (ε : ℝ) < 1 := by exact_mod_cast hε1
  have hδ0 : (0 : ℝ) < δ := by exact_mod_cast hδ
  have hδ1' : (δ : ℝ) < 1 := by exact_mod_cast hδ1
  have hacc0 : (0 : ℝ) < accQ V ε := by
    have : (0 : ℚ) < accQ V ε := by unfold accQ; have := (tauQ_pos_le (V := V) hε hε1).1; positivity
    exact_mod_cast this
  have hacc1 : (accQ V ε : ℝ) ≤ 1 := by
    have h4 : ((tauQ V ε : ℚ) : ℝ) ≤ ((1 / 4 : ℚ) : ℝ) := Rat.cast_le.2 (tauQ_pos_le (V := V) hε hε1).2
    have : (accQ V ε : ℝ) = (tauQ V ε : ℝ) / 8 := by simp [accQ]
    norm_num at h4
    linarith
  obtain ⟨hf0, hf1⟩ := failQ_pos_le (G := G) (A := A) (β := β) (ε := ε) hδ hδ1
  have hf0' : (0 : ℝ) < failQ G A β ε δ := by exact_mod_cast hf0
  have hf1' : (failQ G A β ε δ : ℝ) ≤ 1 := by exact_mod_cast hf1
  have hlog := log_inv_failQ_le (G := G) (A := A) (β := β) (ε := ε) (p := p) hδ hδ1
  have hacc := inv_accQ_le (G := G) (p := p) (V := V) hε
  have hE : (1 : ℝ) ≤ 1 / (ε : ℝ) := by rw [le_div_iff₀ hε0]; linarith
  have hN1 : (1 : ℝ) ≤ sizeN G p := by
    unfold sizeN
    have := Nat.cast_nonneg (α := ℝ) (Fintype.card V)
    have := Nat.cast_nonneg (α := ℝ) G.edgeFinset.card
    have := Nat.cast_nonneg (α := ℝ) p
    linarith
  have hlog0 : 0 ≤ 8 * Real.log (1 / (failQ G A β ε δ : ℝ)) + 3 := by
    have : 0 ≤ Real.log (1 / (failQ G A β ε δ : ℝ)) :=
      Real.log_nonneg (by rw [le_div_iff₀ hf0']; linarith)
    linarith
  have key : ∀ Ns l : ℝ, 0 ≤ Ns → Ns ≤ sizeN G p → 0 < l →
      1 / l ≤ 2 ^ 22 * sizeN G p ^ 7 * (1 / (ε : ℝ)) ^ 3 →
      2 ^ 30 * (8 * Real.log (1 / (failQ G A β ε δ : ℝ)) + 3) * Ns ^ 20 * (1 / l) ^ 7 *
          (1 / (accQ V ε : ℝ)) ^ 5 ≤
        2 ^ 213 * sizeN G p ^ 76 * (1 / (ε : ℝ)) ^ 26 * (Real.log (1 / (δ : ℝ)) + 1) := by
    intro Ns l hNs0 hNs hl hinv
    have hL : 0 ≤ Real.log (1 / (δ : ℝ)) :=
      Real.log_nonneg (by rw [le_div_iff₀ hδ0]; linarith)
    have hNn : 0 ≤ sizeN G p := by linarith
    calc 2 ^ 30 * (8 * Real.log (1 / (failQ G A β ε δ : ℝ)) + 3) * Ns ^ 20 * (1 / l) ^ 7 *
          (1 / (accQ V ε : ℝ)) ^ 5
        ≤ 2 ^ 30 * (11 * sizeN G p ^ 2 * (Real.log (1 / (δ : ℝ)) + 1)) * sizeN G p ^ 20 *
            (2 ^ 22 * sizeN G p ^ 7 * (1 / (ε : ℝ)) ^ 3) ^ 7 *
            (2 ^ 5 * sizeN G p * (1 / (ε : ℝ))) ^ 5 := by gcongr
      _ = 11 * 2 ^ 209 * sizeN G p ^ 76 * (1 / (ε : ℝ)) ^ 26 *
            (Real.log (1 / (δ : ℝ)) + 1) := by ring
      _ ≤ 2 ^ 213 * sizeN G p ^ 76 * (1 / (ε : ℝ)) ^ 26 * (Real.log (1 / (δ : ℝ)) + 1) := by
          gcongr
          norm_num
  have hn : (Fintype.card V : ℝ) ≤ Fintype.card V := le_rfl
  rcases s with _ | ⟨c, _ | j⟩
  · obtain ⟨hl0, hl1⟩ := lamR_pos_le (G := G) (A := A) (β := β) hε hε1
    have hl0' : (0 : ℝ) < lamR G A β ε := by exact_mod_cast hl0
    have hl1' : (lamR G A β ε : ℝ) ≤ 1 := by exact_mod_cast hl1
    refine (estLen_le hl0' hl1' hacc0 hacc1 hf0' hf1').trans
      (key _ _ (by positivity) ?_ hl0' (inv_lamR_le hε hε1))
    have h1 : (Fintype.card (RP G A β ε) : ℝ) ≤ Fintype.card V := by exact_mod_cast card_RP_le
    have h2 : ((remGraph G (betaR β) (etaR G ε) A).edgeFinset.card : ℝ) ≤ G.edgeFinset.card := by
      exact_mod_cast remGraph_card_edges_le
    unfold sizeN
    linarith
  · obtain ⟨hl0, hl1⟩ := lamC_pos_le (G := G) (A := A) (β := β) hε hε1 c
    have hl0' : (0 : ℝ) < lamC G A β ε c := by exact_mod_cast hl0
    have hl1' : (lamC G A β ε c : ℝ) ≤ 1 := by exact_mod_cast hl1
    refine (estLen_le hl0' hl1' hacc0 hacc1 hf0' hf1').trans
      (key _ _ (by positivity) ?_ hl0' (inv_lamC_le hε hε1 c))
    have h1 : (Fintype.card c : ℝ) ≤ Fintype.card V := by exact_mod_cast card_comp_le c
    have h2 : (c.toSimpleGraph.edgeFinset.card : ℝ) ≤ G.edgeFinset.card := by
      exact_mod_cast cGraph_card_edges_le c
    unfold sizeN
    linarith
  · obtain ⟨hl0, hl1⟩ := lamC_pos_le (G := G) (A := A) (β := β) hε hε1 c
    have hl0' : (0 : ℝ) < lamC G A β ε c := by exact_mod_cast hl0
    have hl1' : (lamC G A β ε c : ℝ) ≤ 1 := by exact_mod_cast hl1
    refine (estLen_le hl0' hl1' hacc0 hacc1 hf0' hf1').trans
      (key _ _ (by positivity) ?_ hl0' (inv_lamC_le hε hε1 c))
    have h1 : (Fintype.card c : ℝ) ≤ Fintype.card V := by exact_mod_cast card_comp_le c
    have h2 : ((peelGraph c.toSimpleGraph j).edgeFinset.card : ℝ) ≤ G.edgeFinset.card := by
      exact_mod_cast peelGraph_card_edges_le c j
    unfold sizeN
    linarith

/-- **The total bit budget is polynomial in `n, m, p, 1/ε, log(1/δ)`.**
Proof: `finalLen = Σ_s subLen s ≤ |Sub| · max` (`Finset.sum_le_card_nsmul`),
`|Sub| ≤ (n+1)(m+1) ≤ N²` (`card_Sub_le`), `subLen_le`, and `N ≥ 1`,
`1/ε ≥ 1`. (S) -/
theorem finalLen_le (hε : 0 < ε) (hε1 : ε < 1) (hδ : 0 < δ) (hδ1 : δ < 1) :
    (finalLen G A p β ε δ : ℝ) ≤
      2 ^ 256 * sizeN G p ^ 80 * (1 / (ε : ℝ)) ^ 32 * (Real.log (1 / (δ : ℝ)) + 1) := by
  have hε0 : (0 : ℝ) < ε := by exact_mod_cast hε
  have hε1' : (ε : ℝ) < 1 := by exact_mod_cast hε1
  have hδ0 : (0 : ℝ) < δ := by exact_mod_cast hδ
  have hδ1' : (δ : ℝ) < 1 := by exact_mod_cast hδ1
  have hN : (2 : ℝ) ≤ sizeN G p := by
    unfold sizeN
    have := Nat.cast_nonneg (α := ℝ) (Fintype.card V)
    have := Nat.cast_nonneg (α := ℝ) G.edgeFinset.card
    have := Nat.cast_nonneg (α := ℝ) p
    linarith
  have hE : (1 : ℝ) ≤ 1 / (ε : ℝ) := by rw [le_div_iff₀ hε0]; linarith
  have hL : (0 : ℝ) ≤ Real.log (1 / (δ : ℝ)) :=
    Real.log_nonneg (by rw [le_div_iff₀ hδ0]; linarith)
  have hS : (Fintype.card (Sub G A β ε) : ℝ) ≤ sizeN G p ^ 2 := by
    have h := card_Sub_le (G := G) (A := A) (β := β) (ε := ε)
    have h' : (Fintype.card (Sub G A β ε) : ℝ) ≤
        ((Fintype.card V : ℝ) + 1) * ((G.edgeFinset.card : ℝ) + 1) := by exact_mod_cast h
    refine h'.trans ?_
    unfold sizeN
    have := Nat.cast_nonneg (α := ℝ) (Fintype.card V)
    have := Nat.cast_nonneg (α := ℝ) G.edgeFinset.card
    have := Nat.cast_nonneg (α := ℝ) p
    nlinarith
  set B : ℝ := 2 ^ 213 * sizeN G p ^ 76 * (1 / (ε : ℝ)) ^ 26 * (Real.log (1 / (δ : ℝ)) + 1)
    with hB
  have hB0 : 0 ≤ B := by rw [hB]; positivity
  unfold finalLen
  push_cast
  calc ∑ s, (subLen G A p β ε δ s : ℝ) ≤ ∑ _s : Sub G A β ε, B :=
        sum_le_sum fun s _ => subLen_le hε hε1 hδ hδ1 s
    _ = (Fintype.card (Sub G A β ε) : ℝ) * B := by rw [sum_const, card_univ, nsmul_eq_mul]
    _ ≤ sizeN G p ^ 2 * B := mul_le_mul_of_nonneg_right hS hB0
    _ ≤ 2 ^ 256 * sizeN G p ^ 80 * (1 / (ε : ℝ)) ^ 32 * (Real.log (1 / (δ : ℝ)) + 1) := by
        rw [hB]
        have h1 : (2 : ℝ) ^ 213 ≤ 2 ^ 256 := pow_le_pow_right₀ (by norm_num) (by norm_num)
        have h2 : sizeN G p ^ 2 * sizeN G p ^ 76 ≤ sizeN G p ^ 80 := by
          rw [← pow_add]; exact pow_le_pow_right₀ (by linarith) (by norm_num)
        have h3 : (1 / (ε : ℝ)) ^ 26 ≤ (1 / (ε : ℝ)) ^ 32 := pow_le_pow_right₀ hE (by norm_num)
        have hN0 : (0 : ℝ) ≤ sizeN G p := by linarith
        calc sizeN G p ^ 2 * (2 ^ 213 * sizeN G p ^ 76 * (1 / (ε : ℝ)) ^ 26 *
              (Real.log (1 / (δ : ℝ)) + 1))
            = 2 ^ 213 * (sizeN G p ^ 2 * sizeN G p ^ 76) * (1 / (ε : ℝ)) ^ 26 *
              (Real.log (1 / (δ : ℝ)) + 1) := by ring
          _ ≤ 2 ^ 256 * sizeN G p ^ 80 * (1 / (ε : ℝ)) ^ 32 *
              (Real.log (1 / (δ : ℝ)) + 1) := by gcongr

end

end Potts.Final
