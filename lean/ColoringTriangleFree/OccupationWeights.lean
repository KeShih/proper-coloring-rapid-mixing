import ColoringTriangleFree.DeletionTree

/-!
# Lemma H3 (occupation weights)

* `occE A K T w = sup_{0 ≤ t ≤ T} w e^{1-t} (1 + K t - A w)₊` for `T ∈ [0, ∞]`.
* `lemma_H3`: if every node `ω` of the deletion tree carries `β(ω) > 0` with
  `λ_{v_ω} ≤ 1/(Δ β(ω))`, a height `η(ω) > 0`, a slope `k(ω) > 0` and `τ(ω) ≥ X(ω)`, and
  `(1/Δ) ∑_i η(ω_i) E_{k(ω), k(ω_i), τ(ω_i)}(ρ a(ω)/a(ω_i)) ≤ e ρ² β(ω) η(ω)` with
  `a = √(η β)`, then `W(ω) = a(ω)(1 + k(ω) X(ω))` satisfies `∑_i p(ω_i) W(ω_i) ≤ ρ W(ω)`.
-/

set_option linter.unusedSectionVars false

open scoped BigOperators ENNReal
open Finset
open ColoringFiveQuarters

namespace ColoringTriangleFree

section Envelope

/-- The integrand `w e^{1-t} (1 + K t - A w)₊`. -/
noncomputable def occEfun (A K w t : ℝ) : ℝ :=
  w * Real.exp (1 - t) * max (1 + K * t - A * w) 0

/-- The envelope `E_{A,K,T}(w) = sup_{0 ≤ t ≤ T} w e^{1-t} (1 + K t - A w)₊`, `T ∈ [0, ∞]`. -/
noncomputable def occE (A K : ℝ) (T : ℝ≥0∞) (w : ℝ) : ℝ :=
  sSup ((fun t : ℝ => occEfun A K w t) '' {t : ℝ | 0 ≤ t ∧ ENNReal.ofReal t ≤ T})

lemma occEfun_nonneg {A K w t : ℝ} (hw : 0 ≤ w) : 0 ≤ occEfun A K w t := by
  unfold occEfun
  exact mul_nonneg (mul_nonneg hw (Real.exp_pos _).le) (le_max_right _ _)

/-- `t e^{-t} ≤ 1` and `e^{-t} ≤ 1` for `t ≥ 0`, hence `e^{1-t}(1 + K t) ≤ e (1 + K)`. -/
lemma occEfun_le_bound {A K w t : ℝ} (hA : 0 ≤ A) (hK : 0 ≤ K) (hw : 0 ≤ w) (ht : 0 ≤ t) :
    occEfun A K w t ≤ w * (Real.exp 1 * (1 + K)) := by
  unfold occEfun
  have hmax : max (1 + K * t - A * w) 0 ≤ 1 + K * t := by
    refine max_le ?_ (by positivity)
    have : 0 ≤ A * w := mul_nonneg hA hw
    linarith
  have hexp : Real.exp (1 - t) * (1 + K * t) ≤ Real.exp 1 * (1 + K) := by
    have h1 : Real.exp (1 - t) = Real.exp 1 * Real.exp (-t) := by
      rw [← Real.exp_add]; congr 1
    rw [h1, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos 1).le
    have he1 : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have het : t * Real.exp (-t) ≤ 1 := by
      have h2 : t ≤ Real.exp t := by linarith [Real.add_one_le_exp t]
      have h3 : t * Real.exp (-t) ≤ Real.exp t * Real.exp (-t) :=
        mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
      rwa [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h3
    have hpos := Real.exp_pos (-t)
    nlinarith [mul_nonneg hK (mul_nonneg ht hpos.le)]
  calc
    w * Real.exp (1 - t) * max (1 + K * t - A * w) 0
        ≤ w * Real.exp (1 - t) * (1 + K * t) :=
          mul_le_mul_of_nonneg_left hmax (mul_nonneg hw (Real.exp_pos _).le)
    _ = w * (Real.exp (1 - t) * (1 + K * t)) := by ring
    _ ≤ w * (Real.exp 1 * (1 + K)) := mul_le_mul_of_nonneg_left hexp hw

lemma occE_bddAbove {A K w : ℝ} (hA : 0 ≤ A) (hK : 0 ≤ K) (hw : 0 ≤ w) (T : ℝ≥0∞) :
    BddAbove ((fun t : ℝ => occEfun A K w t) '' {t : ℝ | 0 ≤ t ∧ ENNReal.ofReal t ≤ T}) := by
  refine ⟨w * (Real.exp 1 * (1 + K)), ?_⟩
  rintro _ ⟨t, ht, rfl⟩
  exact occEfun_le_bound hA hK hw ht.1

/-- Every value of the integrand at an admissible `t` is below the envelope. -/
lemma le_occE {A K w : ℝ} (hA : 0 ≤ A) (hK : 0 ≤ K) (hw : 0 ≤ w) {T : ℝ≥0∞} {t : ℝ}
    (ht0 : 0 ≤ t) (htT : ENNReal.ofReal t ≤ T) :
    occEfun A K w t ≤ occE A K T w :=
  le_csSup (occE_bddAbove hA hK hw T) ⟨t, ⟨ht0, htT⟩, rfl⟩

/-- The envelope is bounded by any uniform bound on the integrand. -/
lemma occE_le {A K w : ℝ} {T : ℝ≥0∞} {B : ℝ}
    (hB : ∀ t : ℝ, 0 ≤ t → ENNReal.ofReal t ≤ T → occEfun A K w t ≤ B) :
    occE A K T w ≤ B := by
  refine csSup_le ?_ ?_
  · exact ⟨_, ⟨0, ⟨le_rfl, by simp⟩, rfl⟩⟩
  · rintro _ ⟨t, ht, rfl⟩
    exact hB t ht.1 ht.2

/-- `sup_w E_{1,1,∞}(w) ≤ 1`: for all `w > 0` and `t ≥ 0`, `w e^{1-t}(1 + t - w)₊ ≤ 1`. -/
lemma occEfun_one_one_le_one {w t : ℝ} (hw : 0 < w) : occEfun 1 1 w t ≤ 1 := by
  unfold occEfun
  rcases le_or_gt (1 + 1 * t - 1 * w) 0 with hneg | hpos
  · rw [max_eq_right hneg, mul_zero]; exact zero_le_one
  · rw [max_eq_left hpos.le]
    -- `w (1 + t - w) ≤ ((1+t)/2)² ≤ e^{t-1}`
    set u : ℝ := (1 + t) / 2 with hu
    have hupos : 0 < u := by rw [hu]; nlinarith
    have h1 : w * (1 + 1 * t - 1 * w) ≤ u ^ 2 := by
      rw [hu]; nlinarith [sq_nonneg (w - (1 + t) / 2)]
    have h2 : u ≤ Real.exp (u - 1) := by linarith [Real.add_one_le_exp (u - 1)]
    have h3 : u ^ 2 ≤ Real.exp (t - 1) := by
      have h4 : u ^ 2 ≤ Real.exp (u - 1) ^ 2 := pow_le_pow_left₀ hupos.le h2 2
      have h5 : Real.exp (u - 1) ^ 2 = Real.exp (t - 1) := by
        rw [sq, ← Real.exp_add]; congr 1; rw [hu]; ring
      linarith
    have h6 : Real.exp (1 - t) * Real.exp (t - 1) = 1 := by
      rw [← Real.exp_add]; simp
    calc
      w * Real.exp (1 - t) * (1 + 1 * t - 1 * w)
          = Real.exp (1 - t) * (w * (1 + 1 * t - 1 * w)) := by ring
      _ ≤ Real.exp (1 - t) * Real.exp (t - 1) :=
          mul_le_mul_of_nonneg_left (h1.trans h3) (Real.exp_pos _).le
      _ = 1 := h6

lemma occE_one_one_le_one {w : ℝ} (hw : 0 < w) (T : ℝ≥0∞) : occE 1 1 T w ≤ 1 :=
  occE_le fun _ _ _ => occEfun_one_one_le_one hw

end Envelope

section H3

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Lemma H3 (occupation weights).**
Let `lam` be positive activities on `U`, `r ∈ U`, `ord` neighbour orderings and `Δ ≥ 1`.
Suppose each node `ω = (S, v)` of the deletion tree rooted at `(U, r)` carries `β(ω) > 0` with
`λ_{v_ω} ≤ 1/(Δ β(ω))`, a height `η(ω) > 0`, a slope `k(ω) > 0`, and `τ(ω) ≥ X(ω)`.
Put `a(ω) = √(η(ω) β(ω))`.  If for some `ρ ∈ (0, 1)` and every node `ω` with children `ω_i`

`(1/Δ) ∑_i η(ω_i) E_{k(ω), k(ω_i), τ(ω_i)}(ρ a(ω)/a(ω_i)) ≤ e ρ² β(ω) η(ω)`,

then `W(ω) = a(ω)(1 + k(ω) X(ω))` satisfies `∑_i p(ω_i) W(ω_i) ≤ ρ W(ω)` at every node. -/
theorem lemma_H3 (F : SimpleGraph V) [DecidableRel F.Adj] (Δ : ℕ) (hΔ : 1 ≤ Δ)
    (U : Finset V) (lam : V → ℝ) (hlam : ∀ w ∈ U, 0 < lam w) (r : V) (hr : r ∈ U)
    (ord : Finset V → V → List V) (hord : IsNbrOrder F ord)
    (β η k : ∀ {S : Finset V} {v : V}, DNode ord U r S v → ℝ)
    (τ : ∀ {S : Finset V} {v : V}, DNode ord U r S v → ℝ≥0∞) (ρ : ℝ)
    (hρ0 : 0 < ρ)
    (hβ : ∀ {S : Finset V} {v : V} (ω : DNode ord U r S v), 0 < β ω)
    (hη : ∀ {S : Finset V} {v : V} (ω : DNode ord U r S v), 0 < η ω)
    (hk : ∀ {S : Finset V} {v : V} (ω : DNode ord U r S v), 0 < k ω)
    (hcap : ∀ {S : Finset V} {v : V} (ω : DNode ord U r S v), lam v ≤ 1 / ((Δ : ℝ) * β ω))
    (hτ : ∀ {S : Finset V} {v : V} (ω : DNode ord U r S v),
      ENNReal.ofReal (occX F ord lam S v) ≤ τ ω)
    (hcontr : ∀ {S : Finset V} {v : V} (ω : DNode ord U r S v),
      (1 / (Δ : ℝ)) * ∑ i : Fin (ord S v).length,
        η (ω.child i) *
          occE (k ω) (k (ω.child i))
            (τ (ω.child i))
            (ρ * Real.sqrt (η ω * β ω) /
              Real.sqrt (η (ω.child i) *
                β (ω.child i))) ≤
        Real.exp 1 * ρ ^ 2 * β ω * η ω) :
    ∀ {S : Finset V} {v : V} (ω : DNode ord U r S v),
      ∑ i : Fin (ord S v).length,
        xiVal F (childSet ord S v i.1) lam ((ord S v).get i) *
          (Real.sqrt (η (ω.child i) *
              β (ω.child i)) *
            (1 + k (ω.child i) *
              occX F ord lam (childSet ord S v i.1) ((ord S v).get i))) ≤
        ρ * (Real.sqrt (η ω * β ω) * (1 + k ω * occX F ord lam S v)) := by
  intro S v ω
  have hnode := ω.isNode
  have hΔpos : (0 : ℝ) < (Δ : ℝ) := by exact_mod_cast hΔ
  obtain ⟨hv, hSU⟩ := hnode.mem_and_subset hord hr
  have hlamS : ∀ w ∈ S, 0 < lam w := fun w hw => hlam w (hSU hw)
  set a : ℝ := Real.sqrt (η ω * β ω) with ha
  have ha_pos : 0 < a := Real.sqrt_pos.mpr (mul_pos (hη ω) (hβ ω))
  have ha_sq : a ^ 2 = η ω * β ω :=
    Real.sq_sqrt (mul_pos (hη ω) (hβ ω)).le
  have he : 0 < Real.exp 1 := Real.exp_pos 1
  -- Per-child bound
  have hchild : ∀ i : Fin (ord S v).length,
      xiVal F (childSet ord S v i.1) lam ((ord S v).get i) *
          (Real.sqrt (η (ω.child i) *
              β (ω.child i)) *
            (1 + k (ω.child i) *
              occX F ord lam (childSet ord S v i.1) ((ord S v).get i))) ≤
        ρ * a * k ω * xiVal F (childSet ord S v i.1) lam ((ord S v).get i) +
          (1 / (Real.exp 1 * ρ * a)) * ((1 / (Δ : ℝ)) *
            (η (ω.child i) *
              occE (k ω) (k (ω.child i))
                (τ (ω.child i))
                (ρ * a /
                  Real.sqrt (η (ω.child i) *
                    β (ω.child i))))) := by
    intro i
    set Si := childSet ord S v i.1 with hSi
    set wi := (ord S v).get i with hwi
    have hnode_i : IsNode ord U r Si wi := IsNode.child hnode i
    obtain ⟨hwi_mem, hSiU⟩ := hnode_i.mem_and_subset hord hr
    have hlamSi : ∀ w ∈ Si, 0 < lam w := fun w hw => hlam w (hSiU hw)
    set p : ℝ := xiVal F Si lam wi with hp
    set ai : ℝ := Real.sqrt (η (ω.child i) * β (ω.child i)) with hai
    set ki : ℝ := k (ω.child i) with hki
    set Xi : ℝ := occX F ord lam Si wi with hXi
    have hp_pos : 0 < p := xiVal_pos F hlamSi hwi_mem
    have hβi := hβ (ω.child i)
    have hηi := hη (ω.child i)
    have hki_pos : 0 < ki := hk (ω.child i)
    have hk_pos : 0 < k ω := hk ω
    have hai_pos : 0 < ai := Real.sqrt_pos.mpr (mul_pos hηi hβi)
    have hai_sq : ai ^ 2 = η (ω.child i) * β (ω.child i) := Real.sq_sqrt (mul_pos hηi hβi).le
    have hXi_nn : 0 ≤ Xi := occX_nonneg hord hlamSi wi
    -- `p ≤ T ≤ λ e^{-X_i} ≤ e^{-X_i}/(Δ β_i)`
    have hp_le : p ≤ Real.exp (-Xi) / ((Δ : ℝ) * β (ω.child i)) := by
      have h1 : p ≤ occOdds F Si lam wi := xiVal_le_occOdds F hlamSi hwi_mem
      have h2 := occOdds_le_lam_exp F hlamSi hwi_mem (hord Si wi).1 (hord Si wi).2
      have h3 : lam wi ≤ 1 / ((Δ : ℝ) * β (ω.child i)) := hcap (ω.child i)
      have h4 : lam wi * Real.exp (-Xi) ≤ (1 / ((Δ : ℝ) * β (ω.child i))) * Real.exp (-Xi) :=
        mul_le_mul_of_nonneg_right h3 (Real.exp_pos _).le
      have h5 : (1 / ((Δ : ℝ) * β (ω.child i))) * Real.exp (-Xi) =
          Real.exp (-Xi) / ((Δ : ℝ) * β (ω.child i)) := by ring
      calc p ≤ occOdds F Si lam wi := h1
        _ ≤ lam wi * Real.exp (-Xi) := h2
        _ ≤ Real.exp (-Xi) / ((Δ : ℝ) * β (ω.child i)) := by rw [← h5]; exact h4
    -- envelope
    set w : ℝ := ρ * a / ai with hw
    have hw_pos : 0 < w := div_pos (mul_pos hρ0 ha_pos) hai_pos
    set E : ℝ := occE (k ω) ki (τ (ω.child i)) w with hE
    have hE_ge : occEfun (k ω) ki w Xi ≤ E :=
      le_occE hk_pos.le hki_pos.le hw_pos.le hXi_nn (hτ (ω.child i))
    set M : ℝ := max (1 + ki * Xi - k ω * w) 0 with hM
    have hM_nn : 0 ≤ M := le_max_right _ _
    have hM_ge : 1 + ki * Xi - k ω * w ≤ M := le_max_left _ _
    have hEfun : occEfun (k ω) ki w Xi = w * Real.exp (1 - Xi) * M := rfl
    -- `e^{-X_i} M ≤ E / (e w)`
    have hexpM : Real.exp (-Xi) * M ≤ E / (Real.exp 1 * w) := by
      rw [le_div_iff₀ (mul_pos he hw_pos)]
      have h1 : Real.exp (-Xi) * M * (Real.exp 1 * w) = w * Real.exp (1 - Xi) * M := by
        have : Real.exp (1 - Xi) = Real.exp 1 * Real.exp (-Xi) := by
          rw [← Real.exp_add]; congr 1
        rw [this]; ring
      rw [h1, ← hEfun]; exact hE_ge
    have hE_nn : 0 ≤ E := (occEfun_nonneg hw_pos.le).trans hE_ge
    -- main computation
    have hsplit : p * (ai * (1 + ki * Xi)) =
        ρ * a * k ω * p + p * ai * (1 + ki * Xi - k ω * w) := by
      rw [hw]; field_simp; ring
    have hbound : p * ai * (1 + ki * Xi - k ω * w) ≤
        (1 / (Real.exp 1 * ρ * a)) * ((1 / (Δ : ℝ)) * (η (ω.child i) * E)) := by
      have h1 : p * ai * (1 + ki * Xi - k ω * w) ≤ p * ai * M :=
        mul_le_mul_of_nonneg_left hM_ge (mul_nonneg hp_pos.le hai_pos.le)
      have h2 : p * ai * M ≤ (Real.exp (-Xi) / ((Δ : ℝ) * β (ω.child i))) * ai * M :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hp_le hai_pos.le) hM_nn
      have h3 : (Real.exp (-Xi) / ((Δ : ℝ) * β (ω.child i))) * ai * M =
          (ai / ((Δ : ℝ) * β (ω.child i))) * (Real.exp (-Xi) * M) := by ring
      have h4 : (ai / ((Δ : ℝ) * β (ω.child i))) * (Real.exp (-Xi) * M) ≤
          (ai / ((Δ : ℝ) * β (ω.child i))) * (E / (Real.exp 1 * w)) :=
        mul_le_mul_of_nonneg_left hexpM (by positivity)
      have h5 : (ai / ((Δ : ℝ) * β (ω.child i))) * (E / (Real.exp 1 * w)) =
          (1 / (Real.exp 1 * ρ * a)) * ((1 / (Δ : ℝ)) * (η (ω.child i) * E)) := by
        rw [hw]
        have hηβ : η (ω.child i) * β (ω.child i) = ai ^ 2 := hai_sq.symm
        have hηi_eq : η (ω.child i) = ai ^ 2 / β (ω.child i) := by
          rw [← hηβ]; field_simp
        rw [hηi_eq]
        field_simp
      linarith
    calc
      p * (ai * (1 + ki * Xi)) = ρ * a * k ω * p + p * ai * (1 + ki * Xi - k ω * w) := hsplit
      _ ≤ ρ * a * k ω * p +
            (1 / (Real.exp 1 * ρ * a)) * ((1 / (Δ : ℝ)) * (η (ω.child i) * E)) := by linarith
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hchild i)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum] at hsum
  have hc := hcontr ω
  have hcoef : 0 ≤ 1 / (Real.exp 1 * ρ * a) := by positivity
  have hfin : (1 / (Real.exp 1 * ρ * a)) * (Real.exp 1 * ρ ^ 2 * β ω * η ω) = ρ * a := by
    have : β ω * η ω = a ^ 2 := by rw [ha_sq]; ring
    calc (1 / (Real.exp 1 * ρ * a)) * (Real.exp 1 * ρ ^ 2 * β ω * η ω)
        = (1 / (Real.exp 1 * ρ * a)) * (Real.exp 1 * ρ ^ 2 * (β ω * η ω)) := by ring
      _ = (1 / (Real.exp 1 * ρ * a)) * (Real.exp 1 * ρ ^ 2 * a ^ 2) := by rw [this]
      _ = ρ * a := by field_simp
  have hX : ∑ i : Fin (ord S v).length,
      xiVal F (childSet ord S v i.1) lam ((ord S v).get i) = occX F ord lam S v := rfl
  rw [hX] at hsum
  calc
    _ ≤ ρ * a * k ω * occX F ord lam S v +
          (1 / (Real.exp 1 * ρ * a)) * ((1 / (Δ : ℝ)) *
            ∑ i : Fin (ord S v).length,
              η (ω.child i) *
                occE (k ω) (k (ω.child i))
                  (τ (ω.child i))
                  (ρ * a /
                    Real.sqrt (η (ω.child i) *
                      β (ω.child i)))) := hsum
    _ ≤ ρ * a * k ω * occX F ord lam S v +
          (1 / (Real.exp 1 * ρ * a)) * (Real.exp 1 * ρ ^ 2 * β ω * η ω) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left hc hcoef)
    _ = ρ * (a * (1 + k ω * occX F ord lam S v)) := by rw [hfin]; ring

/-- Lemma H3 for node data depending only on the label `(S, v)` of a node. -/
theorem lemma_H3_labels (F : SimpleGraph V) [DecidableRel F.Adj] (Δ : ℕ) (hΔ : 1 ≤ Δ)
    (U : Finset V) (lam : V → ℝ) (hlam : ∀ w ∈ U, 0 < lam w) (r : V) (hr : r ∈ U)
    (ord : Finset V → V → List V) (hord : IsNbrOrder F ord)
    (β η k : Finset V → V → ℝ) (τ : Finset V → V → ℝ≥0∞) (ρ : ℝ)
    (hρ0 : 0 < ρ)
    (hβ : ∀ S v, IsNode ord U r S v → 0 < β S v)
    (hη : ∀ S v, IsNode ord U r S v → 0 < η S v)
    (hk : ∀ S v, IsNode ord U r S v → 0 < k S v)
    (hcap : ∀ S v, IsNode ord U r S v → lam v ≤ 1 / ((Δ : ℝ) * β S v))
    (hτ : ∀ S v, IsNode ord U r S v → ENNReal.ofReal (occX F ord lam S v) ≤ τ S v)
    (hcontr : ∀ S v, IsNode ord U r S v →
      (1 / (Δ : ℝ)) * ∑ i : Fin (ord S v).length,
        η (childSet ord S v i.1) ((ord S v).get i) *
          occE (k S v) (k (childSet ord S v i.1) ((ord S v).get i))
            (τ (childSet ord S v i.1) ((ord S v).get i))
            (ρ * Real.sqrt (η S v * β S v) /
              Real.sqrt (η (childSet ord S v i.1) ((ord S v).get i) *
                β (childSet ord S v i.1) ((ord S v).get i))) ≤
        Real.exp 1 * ρ ^ 2 * β S v * η S v) :
    ∀ S v, IsNode ord U r S v →
      ∑ i : Fin (ord S v).length,
        xiVal F (childSet ord S v i.1) lam ((ord S v).get i) *
          (Real.sqrt (η (childSet ord S v i.1) ((ord S v).get i) *
              β (childSet ord S v i.1) ((ord S v).get i)) *
            (1 + k (childSet ord S v i.1) ((ord S v).get i) *
              occX F ord lam (childSet ord S v i.1) ((ord S v).get i))) ≤
        ρ * (Real.sqrt (η S v * β S v) * (1 + k S v * occX F ord lam S v)) := by
  intro S v hnode
  -- every `IsNode` is the label of some node of the tree
  obtain ⟨ω⟩ : Nonempty (DNode ord U r S v) := by
    induction hnode with
    | root => exact ⟨DNode.root⟩
    | child _ i ih => obtain ⟨ω'⟩ := ih; exact ⟨ω'.child i⟩
  exact lemma_H3 F Δ hΔ U lam hlam r hr ord hord (fun {S v} _ => β S v) (fun {S v} _ => η S v)
    (fun {S v} _ => k S v) (fun {S v} _ => τ S v) ρ hρ0
    (fun {S v} ω => hβ S v ω.isNode) (fun {S v} ω => hη S v ω.isNode)
    (fun {S v} ω => hk S v ω.isNode) (fun {S v} ω => hcap S v ω.isNode)
    (fun {S v} ω => hτ S v ω.isNode) (fun {S v} ω => hcontr S v ω.isNode) ω

end H3

end ColoringTriangleFree
