import Potts.Hardness.Contraction
import Potts.Hardness.Logical
import Potts.Hardness.Decoder

/-!
# Layer (i): the conditional gap-preserving reduction from MaxCut

Root module of the conditional reduction layer. The main theorem
`maxCut_gap_reduction` is the formal content of CUT.md together with 01 §§5–6:
for fixed `q ≥ 2`, `0 ≤ B < 1`, and assuming the port estimate (P2) for `q, Δ, B`, every
bounded-degree MaxCut gap `a < b` admits finitely many hard-coded objects (a phase law, a
fixed intact graph `G_*` with port tuples, a clique size, level weights and an
amplification factor), a constant `C`, an accuracy `η > 0` and positive rationals `U, V`
such that for every input graph `D` of maximum degree at most `d₀`, without isolated
vertices and with `m > 0` edges, the explicit graph `H(D) = R.graph D`

* is simple (a `SimpleGraph`), triangle-free and `Δ`-regular,
* has `N · g ≤ C m` vertices, where `N = 2 |V(D)| + z' m` is the number of logical
  vertices and `g = |V(G_*)|`,
* and for every estimate `Ẑ` with `e^{-η n} Z ≤ Ẑ ≤ e^{η n} Z` (`n = N g`,
  `Z = Z_{H(D)}`), `Ẑ > U^N V^m` holds if `MaxCut(D) ≥ b m` and fails if
  `MaxCut(D) ≤ a m`.

The threshold `U^N V^m` carries the graph-dependent baseline `N log Z_{G_*}`
(audit correction 5).

## Premises (the complete list)

* **(P2) port estimate** — the hypothesis `PortEstimate q Δ B` (`Potts/Hardness/Defs.lean`),
  the "precise conclusion" of PORTS.md (01 (5) for `B > 0`, 02 (6) for `B = 0`, with the
  joint conditioning of audit correction 4 and the diagonal selection of PORTS §5). It is
  a hypothesis of the theorem, not an axiom. Layer (ii) (the directory `Potts/Hardness/Ports/`,
  root `Potts/Hardness/Ports/Main.lean`) proves it on the whole range `q, Δ ≥ 3`,
  `0 ≤ B < 1`, `q < (1 - B) Δ` as `Potts.Hardness.Ports.portEstimateClaim`; the resulting
  unconditional forms are in `Potts/Hardness/Unconditional.lean`
  (`maxCut_gap_reduction_below`). Of its fields the reduction uses: the phase
  law (positive, summing to one), the strictly positive cavity probability vectors, the
  injectivity and nonuniformity of the left cavity vectors, the colour-permutation
  action, and for every `M` a gadget family (simple bipartite `Δ`-regular `G_*`, ordered
  port tuples with distinct marks at pairwise distance at least three after deletion)
  with tolerance `ε = 1`.
* **(P1) NP-hardness of the bounded-degree MaxCut gap promise** — not used by any formal
  statement; documented in layer (iii) (`Potts/Hardness/Complexity.lean`).

Everything else is proved here, axiom-clean: gadget assembly (`Assembly`, `Edges`),
tensor contraction and the `e^{±N}` bound with (7) (`Contraction`), strict negativity of
the score form (`NegDef`), the unique optimal histogram (`Dirichlet`, `HistAux`,
`Histogram`), level weights and Boolean labels (`Levels`), the logical multigraph and
(10) (`Logical`), and the rational-threshold arithmetic (`Decoder`).

Polynomial-time computability of `D ↦ H(D)` and of the threshold is a runtime claim
outside the formal statement: the construction copies fixed finite pieces along the
input, and `U^N V^m` has `O(m)` bits. The formal statement records the size bound.
The strict inequality `q < (1 - B) Δ` is used only through (P2).
-/

open Finset
open scoped Classical

namespace Potts.Hardness

noncomputable section

/-- The finitely many hard-coded objects of the reduction: a phase law with a port
family of tolerance one for all port counts `m ≤ M`, the number `z'` of shared clique
slots, the amplification factor `k` and the level weights `w₁, w₂, w₃`. -/
structure ReductionData (q Δ : ℕ) (B : ℝ) where
  P : PhaseData q
  M : ℕ
  F : PortFamily q Δ B P M 1
  z' : ℕ
  k : ℕ
  w₁ : ℕ
  w₂ : ℕ
  w₃ : ℕ

namespace ReductionData

variable {q Δ : ℕ} {B : ℝ} (R : ReductionData q Δ B)
variable {W : Type*} [Fintype W] [LinearOrder W]

/-- The number of logical vertices `N = 2 |V(D)| + z' m`. -/
def N (D : SimpleGraph W) : ℕ := 2 * Fintype.card W + R.z' * #D.edgeFinset

/-- The physical graph `H(D)`. -/
def graph (D : SimpleGraph W) : SimpleGraph (LVert D R.z' × Fin R.F.g) :=
  R.F.toGadgets.phys (lends D R.z' R.k R.w₁ R.w₂ R.w₃)

end ReductionData

/-- **Layer (i), main theorem.** The conditional gap-preserving reduction from
bounded-degree MaxCut to approximating the antiferromagnetic Potts partition function
on simple triangle-free `Δ`-regular graphs within `exp(η n)`. -/
theorem maxCut_gap_reduction {q Δ : ℕ} {B : ℝ} (hP2 : PortEstimate q Δ B) (hq : 2 ≤ q)
    (hB0 : 0 ≤ B) (hB1 : B < 1) (d₀ : ℕ) {a b : ℝ} (hab : a < b) :
    ∃ (R : ReductionData q Δ B) (C : ℕ) (η : ℝ) (U V : ℚ), 0 < η ∧ 0 < U ∧ 0 < V ∧
      ∀ {W : Type} [Fintype W] [LinearOrder W] (D : SimpleGraph W),
        (∀ w, D.degree w ≤ d₀) → (∀ w, 0 < D.degree w) → 0 < #D.edgeFinset →
        (R.graph D).CliqueFree 3 ∧ (R.graph D).IsRegularOfDegree Δ ∧
        Fintype.card (LVert D R.z' × Fin R.F.g) = R.N D * R.F.g ∧
        R.N D * R.F.g ≤ C * #D.edgeFinset ∧
        ∀ Zhat : ℝ,
          Real.exp (-(η * (R.N D * R.F.g))) * pottsZ q B (R.graph D) ≤ Zhat →
          Zhat ≤ Real.exp (η * (R.N D * R.F.g)) * pottsZ q B (R.graph D) →
          ((b * #D.edgeFinset ≤ maxCut D →
              (U : ℝ) ^ R.N D * (V : ℝ) ^ #D.edgeFinset < Zhat) ∧
            (maxCut D ≤ a * #D.edgeFinset →
              Zhat ≤ (U : ℝ) ^ R.N D * (V : ℝ) ^ #D.edgeFinset)) := by
  obtain ⟨P, hP⟩ := hP2
  -- the phase set is nonempty
  have hne : Nonempty (Fin P.n) := by
    by_contra h
    rw [not_nonempty_iff] at h
    have := P.lam_sum
    rw [Finset.univ_eq_empty, Finset.sum_empty] at this
    exact zero_ne_one this
  have hn : 0 < P.n := by
    obtain ⟨s⟩ := hne
    exact Nat.lt_of_le_of_lt (Nat.zero_le _) s.isLt
  -- the per-edge gadget: shared slots, level weights, `L`, `γ`
  obtain ⟨z', w₁, w₂, w₃, L, γ, s₀, t₀, c₀, hγ, -, hup, h₁, h₂, h₃, h₄⟩ :=
    edge_gadget (P.A B) (P.A_symm B) (fun a ha ha0 => P.qf_A_neg hq hB0 hB1 a ha ha0)
      P.actPerm (fun π s t => by simp [PhaseData.actPerm, P.A_act])
      (fun s => by
        obtain ⟨π, hπ⟩ := P.exists_act_ne s
        exact ⟨π, by simpa [PhaseData.actPerm] using hπ⟩) hn
  -- the smallest phase weight and the error rate `E = 1 + log (1/λ_min)`
  obtain ⟨smin, -, hmin⟩ := Finset.exists_min_image Finset.univ P.lam Finset.univ_nonempty
  set lmin := P.lam smin with hlmin
  have hlmin0 : 0 < lmin := P.lam_pos smin
  have hlmin1 : lmin ≤ 1 := by
    rw [← P.lam_sum]
    exact Finset.single_le_sum (fun s _ => (P.lam_pos s).le) (Finset.mem_univ smin)
  have hmin' : ∀ s, lmin ≤ P.lam s := fun s => hmin s (Finset.mem_univ s)
  set E := 1 - Real.log lmin with hEdef
  have hE : 1 ≤ E := by have := Real.log_nonpos hlmin0.le hlmin1; linarith
  -- the amplification factor `k`
  have hδ : 0 < b - a := sub_pos.2 hab
  set C₀ : ℝ := (z' : ℝ) + 4 with hC₀def
  have hC₀ : 0 < C₀ := by rw [hC₀def]; positivity
  obtain ⟨k, hkE, hk1⟩ : ∃ k : ℕ, C₀ * E < k * γ * (b - a) / 8 ∧ 1 ≤ k := by
    refine ⟨⌈8 * C₀ * E / (γ * (b - a))⌉₊ + 1, ?_, by omega⟩
    have hγδ : 0 < γ * (b - a) := mul_pos hγ hδ
    have h1 := Nat.le_ceil (8 * C₀ * E / (γ * (b - a)))
    rw [div_le_iff₀ hγδ] at h1
    push_cast
    nlinarith
  have hkγ : 0 < (k : ℝ) * γ := mul_pos (by exact_mod_cast hk1) hγ
  -- the port family for all port counts that occur
  set M := 2 * (d₀ + 1) * Fintype.card (Kind z' w₁ w₂ w₃) * k with hM
  obtain ⟨F⟩ := hP M 1 one_pos
  have hZs : 0 < pottsZ q B F.G := F.pottsZ_G_pos hq hB0
  -- the accuracy `η` and the rational threshold constants
  set η : ℝ := (k : ℝ) * γ * (b - a) / (16 * C₀ * (F.g + 1)) with hηdef
  have hθ : 0 < (k : ℝ) * γ * (b - a) := mul_pos hkγ hδ
  have hη : 0 < η :=
    div_pos hθ (mul_pos (mul_pos (by norm_num) hC₀) (by positivity))
  set θU : ℝ := (k : ℝ) * γ * (b - a) / (16 * C₀) with hθU
  have hθU0 : 0 < θU := div_pos hθ (mul_pos (by norm_num) hC₀)
  obtain ⟨U, hU1, hU2⟩ := exists_rat_btwn (show pottsZ q B F.G * Real.exp (-θU) <
      pottsZ q B F.G * Real.exp θU from
    mul_lt_mul_of_pos_left (Real.exp_lt_exp.2 (by linarith)) hZs)
  set cV : ℝ := k * L + (k : ℝ) * γ * (a + b) / 2 with hcV
  set θV : ℝ := (k : ℝ) * γ * (b - a) / 16 with hθV
  have hθV0 : 0 < θV := div_pos hθ (by norm_num)
  obtain ⟨V, hV1, hV2⟩ := exists_rat_btwn (show Real.exp (cV - θV) < Real.exp (cV + θV) from
    Real.exp_lt_exp.2 (by linarith))
  have hUpos : (0 : ℝ) < U := lt_trans (mul_pos hZs (Real.exp_pos _)) hU1
  have hVpos : (0 : ℝ) < V := lt_trans (Real.exp_pos _) hV1
  have hlogU : |Real.log U - Real.log (pottsZ q B F.G)| < θU := by
    rw [abs_sub_lt_iff]
    have e1 := Real.log_lt_log hUpos hU2
    have e2 := Real.log_lt_log (mul_pos hZs (Real.exp_pos _)) hU1
    rw [Real.log_mul hZs.ne' (Real.exp_pos _).ne', Real.log_exp] at e1 e2
    constructor <;> linarith
  have hlogV : |Real.log V - cV| < θV := by
    rw [abs_sub_lt_iff]
    have e1 := Real.log_lt_log hVpos hV2
    have e2 := Real.log_lt_log (Real.exp_pos _) hV1
    rw [Real.log_exp] at e1 e2
    constructor <;> linarith
  refine ⟨⟨P, M, F, z', k, w₁, w₂, w₃⟩, (z' + 4) * F.g, η, U, V, hη,
    by exact_mod_cast hUpos, by exact_mod_cast hVpos, ?_⟩
  intro W _ _ D hdegD hiso hm
  have hdeg : ∀ v, ldeg (lends D z' k w₁ w₂ w₃) v ≤ M := ldeg_lends_le D hdegD z' k w₁ w₂ w₃
  have hcardΛ : Fintype.card (LVert D z') = 2 * Fintype.card W + z' * #D.edgeFinset :=
    card_LVert D z'
  have hW := card_le_two_mul_edges D hiso
  set m := #D.edgeFinset with hmdef
  set N := 2 * Fintype.card W + z' * m with hNdef
  have hNle : N ≤ (z' + 4) * m := by rw [hNdef]; nlinarith
  refine ⟨F.toGadgets.phys_cliqueFree hdeg, F.toGadgets.phys_regular hdeg, ?_, ?_, ?_⟩
  · rw [Fintype.card_prod, Fintype.card_fin, hcardΛ]
    rfl
  · show N * F.g ≤ (z' + 4) * F.g * m
    calc N * F.g ≤ (z' + 4) * m * F.g := Nat.mul_le_mul_right _ hNle
      _ = (z' + 4) * F.g * m := by ring
  intro Zhat hlowhat huphat
  -- (10) amplified and (11)
  obtain ⟨-, hmax, hatt⟩ := lscore_lends_bounds D (P.A B) (k := k) hγ hup h₁ h₂ h₃ h₄
  obtain ⟨hid1, hid2⟩ := ideal_bounds P hq hB0 (lends D z' k w₁ w₂ w₃) hmax hatt hlmin0.le hmin'
  obtain ⟨hZ1, hZ2⟩ := F.pottsZ_phys_bounds hq hB0 hdeg
  rw [hcardΛ] at hid1 hZ1 hZ2
  set S := (k : ℝ) * (L * m + γ * maxCut D) with hSdef
  set ZP := pottsZ q B (F.toGadgets.phys (lends D z' k w₁ w₂ w₃)) with hZP
  set Zs := pottsZ q B F.G with hZsdef
  set I := ideal P B (lends D z' k w₁ w₂ w₃) with hIdef
  have hNcast : ((2 * Fintype.card W + z' * m : ℕ) : ℝ) = (N : ℝ) := rfl
  have hI0 : 0 < I := lt_of_lt_of_le (mul_pos (pow_pos hlmin0 _) (Real.exp_pos _)) hid1
  have hZP0 : 0 < ZP :=
    lt_of_lt_of_le (mul_pos (mul_pos (Real.exp_pos _) hI0) (pow_pos hZs _)) hZ1
  have hlow : Real.exp (-(E * N)) * Real.exp S * Zs ^ N ≤ ZP := by
    calc Real.exp (-(E * N)) * Real.exp S * Zs ^ N
        = Real.exp (-(1 * (N : ℝ))) * (lmin ^ N * Real.exp S) * Zs ^ N := by
          rw [show -(E * N) = -(1 * (N : ℝ)) + N * Real.log lmin by rw [hEdef]; ring,
            Real.exp_add, Real.exp_nat_mul, Real.exp_log hlmin0]
          ring
      _ ≤ Real.exp (-(1 * (N : ℝ))) * I * Zs ^ N := by gcongr
      _ ≤ ZP := hZ1
  have hupp : ZP ≤ Real.exp N * Real.exp S * Zs ^ N := by
    calc ZP ≤ Real.exp (1 * (N : ℝ)) * I * Zs ^ N := hZ2
      _ ≤ Real.exp (1 * (N : ℝ)) * Real.exp S * Zs ^ N := by gcongr
      _ = Real.exp N * Real.exp S * Zs ^ N := by rw [one_mul]
  have hNR : (N : ℝ) ≤ C₀ * m := by
    rw [hC₀def]; exact_mod_cast hNle
  have hCη : C₀ * η * F.g ≤ (k : ℝ) * γ * (b - a) / 16 := by
    rw [hηdef]
    have hg0 : (0 : ℝ) ≤ F.g := Nat.cast_nonneg _
    rw [show C₀ * ((k : ℝ) * γ * (b - a) / (16 * C₀ * (F.g + 1))) * F.g =
        (k : ℝ) * γ * (b - a) / 16 * (F.g / (F.g + 1)) by field_simp]
    have : (F.g : ℝ) / (F.g + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith
    exact mul_le_of_le_one_right (div_pos hθ (by norm_num)).le this
  have key := threshold_separates (N := N) (m := m) (Zs := Zs) (ZP := ZP) (Zhat := Zhat)
    (U := U) (V := V) (S := S) (kL := k * L) (kγ := k * γ) (a := a) (b := b) (E := E) (η := η)
    (g := F.g) (C₀ := C₀) (MC := maxCut D) hZs hZP0 hUpos hVpos hm hkγ hab hC₀
    (Nat.cast_nonneg _) hη.le (by rw [hSdef]; ring) hlow hupp hE hlowhat huphat hNR
    hkE hCη hlogU hlogV
  exact ⟨key.1, fun h => (key.2 h).le⟩

/-- The reduction under the parameter-range form of (P2). -/
theorem maxCut_gap_reduction_of_claim (hP2 : PortEstimateClaim) {q Δ : ℕ} {B : ℝ}
    (hq : 3 ≤ q) (hΔ : 3 ≤ Δ) (hB0 : 0 ≤ B) (hB1 : B < 1) (hqΔ : (q : ℝ) < (1 - B) * Δ)
    (d₀ : ℕ) {a b : ℝ} (hab : a < b) :
    ∃ (R : ReductionData q Δ B) (C : ℕ) (η : ℝ) (U V : ℚ), 0 < η ∧ 0 < U ∧ 0 < V ∧
      ∀ {W : Type} [Fintype W] [LinearOrder W] (D : SimpleGraph W),
        (∀ w, D.degree w ≤ d₀) → (∀ w, 0 < D.degree w) → 0 < #D.edgeFinset →
        (R.graph D).CliqueFree 3 ∧ (R.graph D).IsRegularOfDegree Δ ∧
        Fintype.card (LVert D R.z' × Fin R.F.g) = R.N D * R.F.g ∧
        R.N D * R.F.g ≤ C * #D.edgeFinset ∧
        ∀ Zhat : ℝ,
          Real.exp (-(η * (R.N D * R.F.g))) * pottsZ q B (R.graph D) ≤ Zhat →
          Zhat ≤ Real.exp (η * (R.N D * R.F.g)) * pottsZ q B (R.graph D) →
          ((b * #D.edgeFinset ≤ maxCut D →
              (U : ℝ) ^ R.N D * (V : ℝ) ^ #D.edgeFinset < Zhat) ∧
            (maxCut D ≤ a * #D.edgeFinset →
              Zhat ≤ (U : ℝ) ^ R.N D * (V : ℝ) ^ #D.edgeFinset)) :=
  maxCut_gap_reduction (hP2 q Δ B hq hΔ hB0 hB1 hqΔ) (by omega) hB0 hB1 d₀ hab

end

end Potts.Hardness
