import ColoringTriangleFree.OccupationWeights

/-!
# Corollary H4 (degree-proportional caps)

For `F` of maximum degree at most `Δ`, `m = sΔ`, `0 < b < e` and caps
`Λ_v = b/(deg_F(v) + m)`, every hard-core measure on an induced subgraph with activities below
the caps has influence row sums at most `CH4 s b` and unit-rate gap at least `thetaH4 s b > 0`.
This is Lemma H3 with `η ≡ 1`, `k ≡ 1`, `τ ≡ ∞`, `β_v = (deg_F(v) + m)/(bΔ)`, `ρ = √(b/e)`,
because `sup_w E_{1,1,∞}(w) ≤ 1`, followed by Lemmas H2 and H1.
-/

set_option linter.unusedSectionVars false

open scoped BigOperators ENNReal
open Finset
open ColoringFiveQuarters

namespace ColoringTriangleFree

section H4

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Degree-proportional cap `Λ_v = b/(deg_F(v) + sΔ)`. -/
noncomputable def capH4 (F : SimpleGraph V) [DecidableRel F.Adj] (Δ : ℕ) (s b : ℝ) (v : V) : ℝ :=
  b / ((F.degree v : ℝ) + s * (Δ : ℝ))

/-- Contraction rate `ρ = √(b/e)`. -/
noncomputable def rhoH4 (b : ℝ) : ℝ := Real.sqrt (b / Real.exp 1)

/-- Influence row-sum bound `C(s, b) = (W₊/W₋) ρ/(1-ρ)` with `W₋ = √(s/b)`,
`W₊ = √((1+s)/b) (1 + b/s)`. -/
noncomputable def CH4 (s b : ℝ) : ℝ :=
  (Real.sqrt ((1 + s) / b) * (1 + b / s) / Real.sqrt (s / b)) * (rhoH4 b / (1 - rhoH4 b))

/-- Cap constant `c₊ = max(b/s, 1/4)`: `Λ_v ≤ c₊/Δ`. -/
noncomputable def cpH4 (s b : ℝ) : ℝ := max (b / s) (1 / 4)

/-- Hard-core gap `θ(s, b) = (3/4)(4c₊)^{-(1 + C(s,b))}`. -/
noncomputable def thetaH4 (s b : ℝ) : ℝ := thetaH1 (cpH4 s b) (CH4 s b)

lemma rhoH4_pos {b : ℝ} (hb : 0 < b) : 0 < rhoH4 b := by
  unfold rhoH4
  exact Real.sqrt_pos.mpr (div_pos hb (Real.exp_pos 1))

lemma rhoH4_lt_one {b : ℝ} (hb : 0 < b) (hbe : b < Real.exp 1) : rhoH4 b < 1 := by
  unfold rhoH4
  have h1 : b / Real.exp 1 < 1 := by
    rw [div_lt_one (Real.exp_pos 1)]
    exact hbe
  have h2 := Real.sqrt_lt_sqrt (div_nonneg hb.le (Real.exp_pos 1).le) h1
  rwa [Real.sqrt_one] at h2

lemma rhoH4_sq {b : ℝ} (hb : 0 < b) : rhoH4 b ^ 2 = b / Real.exp 1 := by
  unfold rhoH4
  exact Real.sq_sqrt (div_nonneg hb.le (Real.exp_pos 1).le)

lemma CH4_nonneg {s b : ℝ} (hs : 0 < s) (hb : 0 < b) (hbe : b < Real.exp 1) : 0 ≤ CH4 s b := by
  unfold CH4
  have h1 := rhoH4_pos hb
  have h2 := rhoH4_lt_one hb hbe
  have h3 : 0 ≤ rhoH4 b / (1 - rhoH4 b) := div_nonneg h1.le (by linarith)
  have h4 : 0 ≤ Real.sqrt ((1 + s) / b) * (1 + b / s) / Real.sqrt (s / b) := by positivity
  exact mul_nonneg h4 h3

lemma capH4_pos (F : SimpleGraph V) [DecidableRel F.Adj] {Δ : ℕ} (hΔ : 1 ≤ Δ) {s b : ℝ}
    (hs : 0 < s) (hb : 0 < b) (v : V) : 0 < capH4 F Δ s b v := by
  unfold capH4
  have hΔpos : (0 : ℝ) < (Δ : ℝ) := by exact_mod_cast hΔ
  have : 0 < (F.degree v : ℝ) + s * (Δ : ℝ) := by positivity
  positivity

lemma capH4_le (F : SimpleGraph V) [DecidableRel F.Adj] {Δ : ℕ} (hΔ : 1 ≤ Δ) {s b : ℝ}
    (hs : 0 < s) (hb : 0 < b) (v : V) : capH4 F Δ s b v ≤ (b / s) / (Δ : ℝ) := by
  unfold capH4
  have hΔpos : (0 : ℝ) < (Δ : ℝ) := by exact_mod_cast hΔ
  rw [div_div]
  refine div_le_div_of_nonneg_left hb.le (by positivity) ?_
  have : (0 : ℝ) ≤ (F.degree v : ℝ) := Nat.cast_nonneg _
  linarith

lemma capH4_ge (F : SimpleGraph V) [DecidableRel F.Adj] {Δ : ℕ} (hΔ : 1 ≤ Δ)
    (hdeg : ∀ v, F.degree v ≤ Δ) {s b : ℝ}
    (hs : 0 < s) (hb : 0 < b) (v : V) : (b / (1 + s)) / (Δ : ℝ) ≤ capH4 F Δ s b v := by
  unfold capH4
  have hΔpos : (0 : ℝ) < (Δ : ℝ) := by exact_mod_cast hΔ
  have hd : (F.degree v : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast hdeg v
  have hd0 : (0 : ℝ) ≤ (F.degree v : ℝ) := Nat.cast_nonneg _
  rw [div_div]
  refine div_le_div_of_nonneg_left hb.le (by positivity) ?_
  nlinarith

/-- **Corollary H4, influence part.**  With caps `Λ_v = b/(deg_F(v) + sΔ)`, `0 < b < e`, all
hard-core measures on induced subgraphs with activities below the caps have absolute influence
row sums at most `CH4 s b`. -/
theorem H4_influence (F : SimpleGraph V) [DecidableRel F.Adj] (Δ : ℕ) (hΔ : 1 ≤ Δ)
    (hdeg : ∀ v, F.degree v ≤ Δ) (s b : ℝ) (hs : 0 < s) (hb : 0 < b) (hbe : b < Real.exp 1)
    (U : Finset V) (lam : {u // u ∈ U} → ℝ)
    (hlam : ∀ u, 0 < lam u ∧ lam u ≤ capH4 F Δ s b u.1) (r : {u // u ∈ U}) :
    ∑ u ∈ Finset.univ.erase r, |hcInf (F.induce (U : Set V)) lam r u| ≤ CH4 s b := by
  have hΔpos : (0 : ℝ) < (Δ : ℝ) := by exact_mod_cast hΔ
  set ρ := rhoH4 b with hρ
  have hρ0 : 0 < ρ := rhoH4_pos hb
  have hρ1 : ρ < 1 := rhoH4_lt_one hb hbe
  let ord : Finset V → V → List V := fun S v => (F.neighborFinset v ∩ S).toList
  have hord : IsNbrOrder F ord := fun S v =>
    ⟨Finset.nodup_toList _, Finset.toList_toFinset _⟩
  have hlen : ∀ S v, ((ord S v).length : ℝ) ≤ (F.degree v : ℝ) := by
    intro S v
    have h1 : (ord S v).length = (F.neighborFinset v ∩ S).card := Finset.length_toList _
    have h2 : (F.neighborFinset v ∩ S).card ≤ F.degree v := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      exact Finset.card_le_card Finset.inter_subset_left
    rw [h1]; exact_mod_cast h2
  set lamE := extAct U lam with hlamE
  have hlamE_pos : ∀ w ∈ U, 0 < lamE w := by
    intro w hw
    simp only [hlamE, extAct, dif_pos hw]
    exact (hlam ⟨w, hw⟩).1
  have hlamE_le : ∀ w ∈ U, lamE w ≤ capH4 F Δ s b w := by
    intro w hw
    simp only [hlamE, extAct, dif_pos hw]
    exact (hlam ⟨w, hw⟩).2
  -- node data
  let β : Finset V → V → ℝ := fun _ v => ((F.degree v : ℝ) + s * (Δ : ℝ)) / (b * (Δ : ℝ))
  let η : Finset V → V → ℝ := fun _ _ => 1
  let k : Finset V → V → ℝ := fun _ _ => 1
  let τ : Finset V → V → ℝ≥0∞ := fun _ _ => ⊤
  have hβpos : ∀ v, 0 < ((F.degree v : ℝ) + s * (Δ : ℝ)) / (b * (Δ : ℝ)) := by
    intro v
    have : 0 < (F.degree v : ℝ) + s * (Δ : ℝ) := by positivity
    positivity
  have hβlo : ∀ v, s / b ≤ ((F.degree v : ℝ) + s * (Δ : ℝ)) / (b * (Δ : ℝ)) := by
    intro v
    rw [div_le_div_iff₀ hb (by positivity)]
    have hd0 : (0 : ℝ) ≤ (F.degree v : ℝ) := Nat.cast_nonneg _
    nlinarith [mul_nonneg hd0 hb.le]
  have hβhi : ∀ v, ((F.degree v : ℝ) + s * (Δ : ℝ)) / (b * (Δ : ℝ)) ≤ (1 + s) / b := by
    intro v
    have hd : (F.degree v : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast hdeg v
    rw [div_le_div_iff₀ (by positivity) hb]
    nlinarith
  have hH3 := lemma_H3_labels F Δ hΔ U lamE hlamE_pos r.1 r.2 ord hord β η k τ ρ hρ0
    (fun S v _ => hβpos v) (fun _ _ _ => one_pos) (fun _ _ _ => one_pos)
    (by
      intro S v hnode
      have hvU := (hnode.mem_and_subset hord r.2).2 (hnode.mem_and_subset hord r.2).1
      have h1 := hlamE_le v hvU
      have h2 : capH4 F Δ s b v =
          1 / ((Δ : ℝ) * (((F.degree v : ℝ) + s * (Δ : ℝ)) / (b * (Δ : ℝ)))) := by
        unfold capH4
        have : 0 < (F.degree v : ℝ) + s * (Δ : ℝ) := by positivity
        field_simp
      rw [← h2]; exact h1)
    (fun _ _ _ => le_top)
    (by
      intro S v hnode
      have hterm : ∀ i : Fin (ord S v).length,
          η (childSet ord S v i.1) ((ord S v).get i) *
            occE (k S v) (k (childSet ord S v i.1) ((ord S v).get i))
              (τ (childSet ord S v i.1) ((ord S v).get i))
              (ρ * Real.sqrt (η S v * β S v) /
                Real.sqrt (η (childSet ord S v i.1) ((ord S v).get i) *
                  β (childSet ord S v i.1) ((ord S v).get i))) ≤ 1 := by
        intro i
        have hwpos : 0 < ρ * Real.sqrt (η S v * β S v) /
            Real.sqrt (η (childSet ord S v i.1) ((ord S v).get i) *
              β (childSet ord S v i.1) ((ord S v).get i)) := by
          have h1 : 0 < Real.sqrt (η S v * β S v) :=
            Real.sqrt_pos.mpr (by simpa [η, β] using hβpos v)
          have h2 : 0 < Real.sqrt (η (childSet ord S v i.1) ((ord S v).get i) *
              β (childSet ord S v i.1) ((ord S v).get i)) :=
            Real.sqrt_pos.mpr (by simpa [η, β] using hβpos ((ord S v).get i))
          exact div_pos (mul_pos hρ0 h1) h2
        have := occE_one_one_le_one hwpos ⊤
        simpa [η, k, τ] using this
      have hsum : ∑ i : Fin (ord S v).length,
          η (childSet ord S v i.1) ((ord S v).get i) *
            occE (k S v) (k (childSet ord S v i.1) ((ord S v).get i))
              (τ (childSet ord S v i.1) ((ord S v).get i))
              (ρ * Real.sqrt (η S v * β S v) /
                Real.sqrt (η (childSet ord S v i.1) ((ord S v).get i) *
                  β (childSet ord S v i.1) ((ord S v).get i))) ≤ (F.degree v : ℝ) := by
        refine (Finset.sum_le_sum fun i _ => hterm i).trans ?_
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
        exact hlen S v
      have hrhs : Real.exp 1 * ρ ^ 2 * β S v * η S v =
          ((F.degree v : ℝ) + s * (Δ : ℝ)) / (Δ : ℝ) := by
        rw [hρ, rhoH4_sq hb]
        simp only [β, η]
        have he : Real.exp 1 ≠ 0 := (Real.exp_pos 1).ne'
        field_simp
      rw [hrhs]
      have h1 : (1 / (Δ : ℝ)) * (F.degree v : ℝ) ≤ ((F.degree v : ℝ) + s * (Δ : ℝ)) / (Δ : ℝ) := by
        rw [one_div_mul_eq_div]
        exact div_le_div_of_nonneg_right (by nlinarith) hΔpos.le
      exact (mul_le_mul_of_nonneg_left hsum (by positivity)).trans h1)
  -- weights
  let W : Finset V → V → ℝ := fun S v =>
    Real.sqrt (η S v * β S v) * (1 + k S v * occX F ord lamE S v)
  have hWbounds : ∀ S v, IsNode ord U r.1 S v →
      Real.sqrt (s / b) ≤ W S v ∧ W S v ≤ Real.sqrt ((1 + s) / b) * (1 + b / s) := by
    intro S v hnode
    obtain ⟨hv, hSU⟩ := hnode.mem_and_subset hord r.2
    have hlamS : ∀ w ∈ S, 0 < lamE w := fun w hw => hlamE_pos w (hSU hw)
    have hX0 : 0 ≤ occX F ord lamE S v := occX_nonneg hord hlamS v
    have hXle : occX F ord lamE S v ≤ b / s := by
      unfold occX
      have hterm : ∀ i : Fin (ord S v).length,
          xiVal F (childSet ord S v i.1) lamE ((ord S v).get i) ≤ (b / s) / (Δ : ℝ) := by
        intro i
        have hnode_i : IsNode ord U r.1 (childSet ord S v i.1) ((ord S v).get i) :=
          IsNode.child hnode i
        obtain ⟨hwi, hSiU⟩ := hnode_i.mem_and_subset hord r.2
        have hlamSi : ∀ w ∈ childSet ord S v i.1, 0 < lamE w := fun w hw => hlamE_pos w (hSiU hw)
        calc
          xiVal F (childSet ord S v i.1) lamE ((ord S v).get i)
              ≤ occOdds F (childSet ord S v i.1) lamE ((ord S v).get i) :=
                xiVal_le_occOdds F hlamSi hwi
          _ ≤ lamE ((ord S v).get i) := occOdds_le_lam F hlamSi hwi
          _ ≤ capH4 F Δ s b ((ord S v).get i) := hlamE_le _ (hSiU hwi)
          _ ≤ (b / s) / (Δ : ℝ) := capH4_le F hΔ hs hb _
      refine (Finset.sum_le_sum fun i _ => hterm i).trans ?_
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hd : (F.degree v : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast hdeg v
      have hl : ((ord S v).length : ℝ) ≤ (Δ : ℝ) := (hlen S v).trans hd
      have hbs : 0 ≤ (b / s) / (Δ : ℝ) := by positivity
      calc ((ord S v).length : ℝ) * ((b / s) / (Δ : ℝ)) ≤ (Δ : ℝ) * ((b / s) / (Δ : ℝ)) :=
            mul_le_mul_of_nonneg_right hl hbs
        _ = b / s := by field_simp
    have ha_lo : Real.sqrt (s / b) ≤ Real.sqrt (η S v * β S v) := by
      refine Real.sqrt_le_sqrt ?_
      simpa [η, β] using hβlo v
    have ha_hi : Real.sqrt (η S v * β S v) ≤ Real.sqrt ((1 + s) / b) := by
      refine Real.sqrt_le_sqrt ?_
      simpa [η, β] using hβhi v
    have ha_nn : 0 ≤ Real.sqrt (η S v * β S v) := Real.sqrt_nonneg _
    have hk1 : k S v = 1 := rfl
    constructor
    · calc Real.sqrt (s / b) = Real.sqrt (s / b) * 1 := (mul_one _).symm
        _ ≤ Real.sqrt (η S v * β S v) * (1 + k S v * occX F ord lamE S v) := by
            refine mul_le_mul ha_lo ?_ zero_le_one ha_nn
            rw [hk1, one_mul]; linarith
    · refine mul_le_mul ha_hi ?_ ?_ (Real.sqrt_nonneg _)
      · rw [hk1, one_mul]; linarith
      · rw [hk1, one_mul]; linarith
  have hWm : 0 < Real.sqrt (s / b) := Real.sqrt_pos.mpr (div_pos hs hb)
  have := lemma_H2_labels F U lam (fun u => (hlam u).1) r ord hord W hWm hρ1 hWbounds hH3
  unfold CH4
  exact this

/-- **Corollary H4 (degree-proportional caps).**
Let `F` have maximum degree at most `Δ ≥ 1`, `m = sΔ` with `s > 0`, `0 < b < e` and
`Λ_v = b/(deg_F(v) + m)`.  Then all hard-core measures on induced subgraphs with activities
below the caps have influence row sums at most `CH4 s b` and unit-rate gap at least
`thetaH4 s b > 0` (and `thetaH4 s b ≤ 1`). -/
theorem corollary_H4 (F : SimpleGraph V) [DecidableRel F.Adj] (Δ : ℕ) (hΔ : 1 ≤ Δ)
    (hdeg : ∀ v, F.degree v ≤ Δ) (s b : ℝ) (hs : 0 < s) (hb : 0 < b) (hbe : b < Real.exp 1) :
    (∀ (U : Finset V) (lam : {u // u ∈ U} → ℝ),
      (∀ u, 0 < lam u ∧ lam u ≤ capH4 F Δ s b u.1) → ∀ r : {u // u ∈ U},
        ∑ u ∈ Finset.univ.erase r, |hcInf (F.induce (U : Set V)) lam r u| ≤ CH4 s b) ∧
    HCGap F (capH4 F Δ s b) (thetaH4 s b) ∧
    0 < thetaH4 s b ∧ thetaH4 s b ≤ 1 := by
  have hΔpos : (0 : ℝ) < (Δ : ℝ) := by exact_mod_cast hΔ
  have hInf : ∀ (U : Finset V) (lam : {u // u ∈ U} → ℝ),
      (∀ u, 0 < lam u ∧ lam u ≤ capH4 F Δ s b u.1) → ∀ r : {u // u ∈ U},
        ∑ u ∈ Finset.univ.erase r, |hcInf (F.induce (U : Set V)) lam r u| ≤ CH4 s b :=
    fun U lam hlam r => H4_influence F Δ hΔ hdeg s b hs hb hbe U lam hlam r
  have hcp : 1 / 4 ≤ cpH4 s b := le_max_right _ _
  have hcp_pos : 0 < cpH4 s b := by linarith
  have hC := CH4_nonneg hs hb hbe
  refine ⟨hInf, ?_, thetaH1_pos hcp_pos _, thetaH1_le_one hcp hC⟩
  refine lemma_H1 F Δ hΔ hdeg (capH4 F Δ s b) (cpH4 s b) hcp ?_ (CH4 s b) hC hInf
  intro v
  refine (capH4_le F hΔ hs hb v).trans ?_
  exact div_le_div_of_nonneg_right (le_max_left _ _) hΔpos.le

end H4

end ColoringTriangleFree
