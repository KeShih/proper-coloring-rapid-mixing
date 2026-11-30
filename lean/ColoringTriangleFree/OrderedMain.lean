import ColoringTriangleFree.OrderedContraction
import ColoringTriangleFree.DegreeCaps

/-!
# Section 6 (general graphs): the hard-core gap for the caps `Λ_v = 1/(Δ (b*_v - δ))`

* `influence_bound`: Proposition O + Lemma H3 + Lemma H2: the influence row sums of all
  hard-core measures on induced subgraphs with activities below the caps are at most the
  absolute constant `CG`.
* `hcGap_of_setting`: Lemma H1 with `c₊ = 7`.
* `hcGeneral_of_propN`: **`PropN W → HCGeneral W`**, with `θ = thetaG = (3/4) 28^{-(1 + CG)}`
  and `Δ₃ = 6000`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open scoped BigOperators ENNReal
open Finset
open ColoringFiveQuarters ColoringTriangleFree

namespace ColoringTriangleFree.OC

/-- Lower bound `W₋ = √(1/3500)` for the weights of the deletion tree. -/
noncomputable def WmG : ℝ := Real.sqrt (1 / 3500)
/-- Upper bound `W₊ = 1943/200` for the weights of the deletion tree. -/
noncomputable def WpG : ℝ := 1943 / 200
/-- Influence row-sum bound `C = (W₊/W₋) ρ/(1 - ρ)`, `ρ = √(e₀/e)`. -/
noncomputable def CG : ℝ := (WpG / WmG) * (rhoG / (1 - rhoG))
/-- The absolute hard-core gap `θ = (3/4) 28^{-(1 + C)}`. -/
noncomputable def thetaG : ℝ := thetaH1 7 CG

lemma WmG_pos : 0 < WmG := Real.sqrt_pos.mpr (by norm_num)

lemma CG_nonneg : 0 ≤ CG := by
  unfold CG
  have h1 := rhoG_pos
  have h2 := rhoG_lt_one
  have h3 := WmG_pos
  have h4 : 0 ≤ rhoG / (1 - rhoG) := div_nonneg h1.le (by linarith)
  have h5 : 0 ≤ WpG / WmG := div_nonneg (by unfold WpG; norm_num) h3.le
  exact mul_nonneg h5 h4

lemma thetaG_pos : 0 < thetaG := thetaH1_pos (by norm_num) _

lemma thetaG_le_one : thetaG ≤ 1 := thetaH1_le_one (by norm_num) CG_nonneg

section Assembly

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {W : Witness} {F : SimpleGraph V} [DecidableRel F.Adj] {Δ : ℕ}
  {b : V → ℝ} {typ : V → Fin 112}

/-- **Influence bound** for the caps of Section 6: Proposition O, Lemma H3 and Lemma H2. -/
theorem influence_bound (hS : Setting W F Δ b typ) (hOC : OrderedContraction W F Δ b typ)
    (U : Finset V) (lam : {u // u ∈ U} → ℝ)
    (hlam : ∀ u, 0 < lam u ∧ lam u ≤ capG W F Δ b typ u.1) (r : {u // u ∈ U}) :
    ∑ u ∈ Finset.univ.erase r, |hcInf (F.induce (U : Set V)) lam r u| ≤ CG := by
  classical
  have hΔpos := hS.Δpos
  have hΔ1 : 1 ≤ Δ := hS.hΔ
  have hsd := sG_sub_delta_pos
  have hsd7 := sG_sub_delta
  -- the orderings of Proposition O
  let ord : Finset V → V → List V := fun S v =>
    if h : v ∈ S then Classical.choose (hOC S v h) else (F.neighborFinset v ∩ S).toList
  have hord : IsNbrOrder F ord := by
    intro S v
    by_cases h : v ∈ S
    · have hspec := Classical.choose_spec (hOC S v h)
      have hord_eq : ord S v = Classical.choose (hOC S v h) := dif_pos h
      rw [hord_eq]
      exact ⟨hspec.1, hspec.2.1⟩
    · have hord_eq : ord S v = (F.neighborFinset v ∩ S).toList := dif_neg h
      rw [hord_eq]
      exact ⟨Finset.nodup_toList _, Finset.toList_toFinset _⟩
  have hcontr0 : ∀ S v, v ∈ S →
      (1 / (Δ : ℝ)) * ∑ i : Fin (ord S v).length,
        W.h (typ ((ord S v).get i))
            (resDeg F Δ (S \ insert v ((ord S v).take i.1).toFinset) ((ord S v).get i)) *
          occE (slopeK (resDeg F Δ S v))
            (slopeK (resDeg F Δ (S \ insert v ((ord S v).take i.1).toFinset) ((ord S v).get i)))
            (ENNReal.ofReal
              (resDeg F Δ (S \ insert v ((ord S v).take i.1).toFinset) ((ord S v).get i) /
                (sG - deltaG)))
            (rhoG *
              Real.sqrt (W.h (typ v) (resDeg F Δ S v) * (bStar W F Δ b typ v - deltaG)) /
              Real.sqrt
                (W.h (typ ((ord S v).get i))
                    (resDeg F Δ (S \ insert v ((ord S v).take i.1).toFinset)
                      ((ord S v).get i)) *
                  (bStar W F Δ b typ ((ord S v).get i) - deltaG))) ≤
        Real.exp 1 * rhoG ^ 2 * (bStar W F Δ b typ v - deltaG) *
          W.h (typ v) (resDeg F Δ S v) := by
    intro S v h
    have hspec := (Classical.choose_spec (hOC S v h)).2.2
    have hord_eq : ord S v = Classical.choose (hOC S v h) := dif_pos h
    rw [hord_eq]
    exact hspec
  have hlen : ∀ S v, ((ord S v).length : ℝ) = ((F.neighborFinset v ∩ S).card : ℝ) := by
    intro S v
    rw [← (hord S v).2, List.toFinset_card_of_nodup (hord S v).1]
  -- activities
  set lamE := extAct U lam with hlamE
  have hlamE_pos : ∀ w ∈ U, 0 < lamE w := by
    intro w hw
    simp only [hlamE, extAct, dif_pos hw]
    exact (hlam ⟨w, hw⟩).1
  have hlamE_le : ∀ w ∈ U, lamE w ≤ capG W F Δ b typ w := by
    intro w hw
    simp only [hlamE, extAct, dif_pos hw]
    exact (hlam ⟨w, hw⟩).2
  -- node data
  let β : Finset V → V → ℝ := fun _ v => bStar W F Δ b typ v - deltaG
  let η : Finset V → V → ℝ := fun S v => W.h (typ v) (resDeg F Δ S v)
  let k : Finset V → V → ℝ := fun S v => slopeK (resDeg F Δ S v)
  let τ : Finset V → V → ℝ≥0∞ := fun S v => ENNReal.ofReal (resDeg F Δ S v / (sG - deltaG))
  have hr0 : ∀ S v, 0 ≤ resDeg F Δ S v := fun S v => resDeg_nonneg F Δ S v
  have hr1 : ∀ S v, resDeg F Δ S v ≤ 1 := fun S v => resDeg_le_one hS S v
  have hβpos : ∀ v, 0 < bStar W F Δ b typ v - deltaG := fun v => hS.bStar_sub_pos v
  have hηlo : ∀ S v, 1 / 500 ≤ W.h (typ v) (resDeg F Δ S v) :=
    fun S v => W.h_lower _ _ ⟨hr0 S v, hr1 S v⟩
  have hηhi : ∀ S v, W.h (typ v) (resDeg F Δ S v) ≤ 1 :=
    fun S v => W.h_upper _ _ ⟨hr0 S v, hr1 S v⟩
  -- `X(ω) ≤ τ(ω)`
  have hXle : ∀ S v, IsNode ord U r.1 S v →
      occX F ord lamE S v ≤ resDeg F Δ S v / (sG - deltaG) := by
    intro S v hnode
    unfold occX
    have hterm : ∀ i : Fin (ord S v).length,
        xiVal F (childSet ord S v i.1) lamE ((ord S v).get i) ≤
          1 / ((Δ : ℝ) * (sG - deltaG)) := by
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
        _ ≤ capG W F Δ b typ ((ord S v).get i) := hlamE_le _ (hSiU hwi)
        _ ≤ 1 / ((Δ : ℝ) * (sG - deltaG)) := hS.capG_le _
    refine (Finset.sum_le_sum fun i _ => hterm i).trans ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hlen S v]
    unfold resDeg
    apply le_of_eq
    field_simp
  have hH3 := lemma_H3_labels F Δ hΔ1 U lamE hlamE_pos r.1 r.2 ord hord β η k τ rhoG rhoG_pos
    (fun S v _ => hβpos v)
    (fun S v _ => by have := hηlo S v; show 0 < W.h (typ v) (resDeg F Δ S v); linarith)
    (fun S v _ => slopeK_pos (hr0 S v))
    (by
      intro S v hnode
      have hvU := (hnode.mem_and_subset hord r.2).2 (hnode.mem_and_subset hord r.2).1
      exact hlamE_le v hvU)
    (fun S v hnode => ENNReal.ofReal_le_ofReal (hXle S v hnode))
    (fun S v hnode => hcontr0 S v (hnode.mem_and_subset hord r.2).1)
  -- weights
  let Wt : Finset V → V → ℝ := fun S v =>
    Real.sqrt (η S v * β S v) * (1 + k S v * occX F ord lamE S v)
  have hWbounds : ∀ S v, IsNode ord U r.1 S v → WmG ≤ Wt S v ∧ Wt S v ≤ WpG := by
    intro S v hnode
    obtain ⟨hv, hSU⟩ := hnode.mem_and_subset hord r.2
    have hlamS : ∀ w ∈ S, 0 < lamE w := fun w hw => hlamE_pos w (hSU hw)
    have hX0 : 0 ≤ occX F ord lamE S v := occX_nonneg hord hlamS v
    have hX7 : occX F ord lamE S v ≤ 7 := by
      refine (hXle S v hnode).trans ?_
      rw [div_le_iff₀ hsd]
      have := hr1 S v
      nlinarith
    have hk0 : 0 < slopeK (resDeg F Δ S v) := slopeK_pos (hr0 S v)
    have hk1 : slopeK (resDeg F Δ S v) ≤ 249 / 200 := slopeK_le (hr1 S v)
    have hβlo : 1 / 7 ≤ bStar W F Δ b typ v - deltaG := by
      have := hS.sG_le_bStar v
      linarith
    have hβhi : bStar W F Δ b typ v - deltaG ≤ 1 := by
      have := hS.bStar_le_bMax v
      have := bMax_lt_half
      have := deltaG_pos
      linarith
    have hprod_lo : 1 / 3500 ≤ η S v * β S v := by
      show 1 / 3500 ≤ W.h (typ v) (resDeg F Δ S v) * (bStar W F Δ b typ v - deltaG)
      have := hηlo S v
      nlinarith
    have hprod_hi : η S v * β S v ≤ 1 := by
      show W.h (typ v) (resDeg F Δ S v) * (bStar W F Δ b typ v - deltaG) ≤ 1
      have h1 := hηhi S v
      have h2 := hηlo S v
      nlinarith
    have ha_lo : WmG ≤ Real.sqrt (η S v * β S v) := Real.sqrt_le_sqrt hprod_lo
    have ha_hi : Real.sqrt (η S v * β S v) ≤ 1 := by
      have := Real.sqrt_le_sqrt hprod_hi
      rwa [Real.sqrt_one] at this
    have ha_nn : 0 ≤ Real.sqrt (η S v * β S v) := Real.sqrt_nonneg _
    have hkX0 : 0 ≤ k S v * occX F ord lamE S v := mul_nonneg hk0.le hX0
    have hkX : k S v * occX F ord lamE S v ≤ 249 / 200 * 7 :=
      mul_le_mul hk1 hX7 hX0 (by norm_num)
    constructor
    · calc WmG = WmG * 1 := (mul_one _).symm
        _ ≤ Real.sqrt (η S v * β S v) * (1 + k S v * occX F ord lamE S v) :=
          mul_le_mul ha_lo (by linarith) zero_le_one ha_nn
    · calc Real.sqrt (η S v * β S v) * (1 + k S v * occX F ord lamE S v)
          ≤ 1 * (1 + 249 / 200 * 7) := mul_le_mul ha_hi (by linarith) (by linarith) zero_le_one
        _ = WpG := by unfold WpG; norm_num
  have := lemma_H2_labels F U lam (fun u => (hlam u).1) r ord hord Wt WmG_pos rhoG_lt_one
    hWbounds hH3
  unfold CG
  exact this

/-- The hard-core gap hypothesis (HC) for the caps of Section 6 (Lemma H1 with `c₊ = 7`). -/
theorem hcGap_of_setting (hS : Setting W F Δ b typ) (hOC : OrderedContraction W F Δ b typ) :
    HCGap F (capG W F Δ b typ) thetaG :=
  lemma_H1 F Δ hS.hΔ hS.hdeg (capG W F Δ b typ) 7 (by norm_num)
    (fun v => (hS.capG_bounds v).2) CG CG_nonneg
    (fun U lam hlam r => influence_bound hS hOC U lam hlam r)

end Assembly

/-- **Proposition N implies the hard-core gap for the caps of Section 6** (Proposition O and
Lemmas H3, H2, H1), with the absolute constants `θ = thetaG` and `Δ₃ = 6000`. -/
theorem hcGeneral_of_propN.{u} (W : Witness) (hN : PropN W) : HCGeneral.{u} W := by
  refine ⟨thetaG, thetaG_pos, thetaG_le_one, 6000, ?_⟩
  intro V _ _ F _ Δ hΔ hdeg hpad b typ hfix htyp
  have hS : Setting W F Δ b typ := ⟨by omega, hdeg, hfix, htyp⟩
  exact hcGap_of_setting hS (ordered_contraction hS hN hΔ hpad)

end ColoringTriangleFree.OC
