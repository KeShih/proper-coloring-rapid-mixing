import Proofs.EstRestore
import Proofs.EstSeparate

/-!
# Est: the upper bound of Lemma 11.2 (`count:failed`)

"Every assignment of `C` has a monochromatic edge.  Erasing one endpoint as above and applying
the colorable bound to `C - i`, which has `P_C` proper colorings, gives
`Z_C ≤ ∑_{e=ij ∈ E(C)} β_e Z(C-i) ≤ S_C P_C exp((s-1)S_C)`, where one endpoint per edge is
fixed in advance."

* `pfOn_le_sum_erase` (generic): with no proper coloring of `V`,
  `Z(V) ≤ ∑_{e} β_e · Z(V - e.1)`.
* `pfOn_hard_eq_card`: with every edge hard, the partition function counts `s.proper`.
* `hardZ_le_exp_sum`: for a failed component,
  `Z_C ≤ exp((|C|-1) S_C) · ∑_e β_e · |proper (C - e.1)|`.
-/

set_option autoImplicit false
noncomputable section
open scoped Classical
namespace Forest.Est
open Forest Forest.Estimator

variable {n : ℕ}

/-- **Every assignment has a monochromatic edge ⟹ `Z(V) ≤ ∑_e β_e · Z(V - e.1)`.** -/
theorem pfOn_le_sum_erase {Lst : Fin n → Finset ℕ} {E : EdgeSet n} {V : Finset (Fin n)}
    {β : Fin n → Fin n → ℚ} (hloop : ∀ e ∈ E, e.1 ≠ e.2)
    (hβ : ∀ e ∈ onSet E V, 0 ≤ β e.1 e.2 ∧ β e.1 e.2 ≤ 1)
    (hmono : ∀ x ∈ Fintype.piFinset (fun k => if k ∈ V then Lst k else ({0} : Finset ℕ)),
      ∃ e ∈ onSet E V, x e.1 = x e.2) :
    pfOn Lst E (fun e a b => if a = b then β e.1 e.2 else 1) V
      ≤ ∑ e ∈ onSet E V,
          β e.1 e.2 * pfOn Lst E (fun e a b => if a = b then β e.1 e.2 else 1) (V.erase e.1) := by
  set w : Fin n × Fin n → ℕ → ℕ → ℚ := fun e a b => if a = b then β e.1 e.2 else 1 with hwdef
  have hw : MonoWeight E V w := by
    refine ⟨fun e he a b => ?_, fun e he a b => ?_, fun e _ a b hab => ?_⟩
    · rw [hwdef]
      dsimp only
      split_ifs
      · exact (hβ e he).1
      · exact zero_le_one
    · rw [hwdef]
      dsimp only
      split_ifs
      · exact (hβ e he).2
      · exact le_rfl
    · rw [hwdef]
      dsimp only
      rw [if_neg hab]
  -- pointwise: the weight is at most the sum over monochromatic edges
  have hpt : ∀ x ∈ Fintype.piFinset (fun k => if k ∈ V then Lst k else ({0} : Finset ℕ)),
      wtV E V w x ≤ ∑ e ∈ onSet E V,
        (if x e.1 = x e.2 then β e.1 e.2 * wtV E (V.erase e.1) w x else 0) := by
    intro x hx
    obtain ⟨e₀, he₀, hm⟩ := hmono x hx
    have hterm : ∀ e ∈ onSet E V,
        0 ≤ (if x e.1 = x e.2 then β e.1 e.2 * wtV E (V.erase e.1) w x else 0) := by
      intro e he
      split_ifs
      · exact mul_nonneg (hβ e he).1 (Finset.prod_nonneg (fun f hf =>
          (monoWeight_mono hw (Finset.erase_subset _ _)).nonneg f hf _ _))
      · exact le_rfl
    refine le_trans ?_ (Finset.single_le_sum hterm he₀)
    rw [if_pos hm]
    have hsub : onSet E (V.erase e₀.1) ⊆ (onSet E V).erase e₀ := by
      intro e he
      obtain ⟨heE, h1, h2⟩ := (pf_mem_onSet E _ e).mp he
      refine Finset.mem_erase.mpr ⟨?_, (pf_mem_onSet E V e).mpr
        ⟨heE, Finset.mem_of_mem_erase h1, Finset.mem_of_mem_erase h2⟩⟩
      rintro rfl
      exact Finset.notMem_erase e.1 V h1
    unfold wtV
    rw [← Finset.mul_prod_erase (onSet E V) _ he₀]
    have hfirst : w e₀ (x e₀.1) (x e₀.2) = β e₀.1 e₀.2 := by
      rw [hwdef]
      dsimp only
      rw [if_pos hm]
    rw [hfirst]
    exact mul_le_mul_of_nonneg_left
      (prod_le_prod_of_subset_le_one hsub _
        (fun e he => hw.nonneg e (Finset.mem_of_mem_erase he) _ _)
        (fun e he => hw.le_one e (Finset.mem_of_mem_erase he) _ _))
      (hβ e₀ he₀).1
  rw [pfOn_eq_sum_wtV]
  refine (Finset.sum_le_sum hpt).trans ?_
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum (fun e he => ?_)
  rw [← Finset.sum_filter, ← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (hβ e he).1
  exact sum_mono_le_pfOn_erase Lst E w V (hloop e ((pf_mem_onSet E V e).mp he).1)
    (fun f hf a b => (monoWeight_mono hw (Finset.erase_subset _ _)).nonneg f hf a b)

/-- **With every edge hard, the partition function counts proper colorings.** -/
theorem pfOn_hard_eq_card (s : Estimator.Setup) (β : Fin s.g.n → Fin s.g.n → ℚ)
    (S : Finset (Fin s.g.n)) :
    pfOn s.g.L s.hardEdges (wSoft β ∅) S = ((s.proper S).card : ℚ) := by
  rw [pfOn_eq_sum_wtV]
  have hpt : ∀ x : Fin s.g.n → ℕ, wtV s.hardEdges S (wSoft β ∅) x
      = if (∀ e ∈ onSet s.hardEdges S, x e.1 ≠ x e.2) then 1 else 0 := by
    intro x
    unfold wtV
    by_cases h : ∀ e ∈ onSet s.hardEdges S, x e.1 ≠ x e.2
    · rw [if_pos h]
      refine Finset.prod_eq_one (fun e he => ?_)
      unfold wSoft
      rw [if_neg (h e he)]
    · rw [if_neg h]
      push Not at h
      obtain ⟨e, he, hm⟩ := h
      refine Finset.prod_eq_zero he ?_
      unfold wSoft
      rw [if_pos hm, if_neg (Finset.notMem_empty e)]
  rw [Finset.sum_congr rfl (fun x _ => hpt x), Finset.sum_boole]
  rfl

/-- The hard graph induced on any `S` satisfies `d ≤ ℓ`. -/
theorem nbV_hard_card_le (s : Estimator.Setup) (hvalid : s.g.valid) (hη0 : 0 < s.η)
    (hη1 : s.η < 1) (S : Finset (Fin s.g.n)) :
    ∀ v ∈ S, (nbV s.hardEdges S v).card ≤ (s.g.L v).card := by
  intro v _
  refine le_trans (Finset.card_le_card (fun j hj => ?_)) (hardDeg_le_card s hvalid hη0 hη1 v)
  exact mem_hardNbr.mpr (mem_nbV.mp hj).2.2

/-- Hard factors lie in `[0,1]`. -/
theorem beta_mem_unit_of_hard (s : Estimator.Setup) (hvalid : s.g.valid)
    (S : Finset (Fin s.g.n)) :
    ∀ e ∈ onSet s.hardEdges S, 0 ≤ s.g.β e.1 e.2 ∧ s.g.β e.1 e.2 ≤ 1 := by
  intro e he
  have heA : e ∈ s.g.activeEdges := hard_subset_active ((pf_mem_onSet _ S e).mp he).1
  have hadj : s.g.graph.Adj e.1 e.2 := by
    have := heA
    unfold CountInput.activeEdges edges at this
    exact (Finset.mem_filter.mp this).2.2
  obtain ⟨-, h0, h1⟩ := hvalid.1 e.1 e.2 hadj
  exact ⟨h0, h1⟩

/-- **Upper bound of Lemma 11.2, before identifying `|proper (C - i)|` with `P_C`.** -/
theorem hardZ_le_exp_sum (s : Estimator.Setup) (hvalid : s.g.valid) (hη0 : 0 < s.η)
    (hη1 : s.η < 1) {C : Finset (Fin s.g.n)} (hC : C ∈ s.failed) :
    (pfOn s.g.L s.hardEdges (fun e a b => if a = b then s.g.β e.1 e.2 else 1) C : ℝ)
      ≤ Real.exp (((C.card : ℝ) - 1) * (s.sumFactors C : ℝ))
          * ∑ e ∈ onSet s.hardEdges C,
              (s.g.β e.1 e.2 : ℝ) * ((s.proper (C.erase e.1)).card : ℝ) := by
  obtain ⟨hCcomp, hCno⟩ := Finset.mem_filter.mp hC
  have hβC := beta_mem_unit_of_hard s hvalid C
  -- every assignment of `C` has a monochromatic hard edge
  have hmono : ∀ x ∈ Fintype.piFinset
      (fun k => if k ∈ C then s.g.L k else ({0} : Finset ℕ)),
      ∃ e ∈ onSet s.hardEdges C, x e.1 = x e.2 := by
    intro x hx
    by_contra hcon
    push Not at hcon
    exact hCno ⟨x, mem_proper_iff.mpr ⟨Fintype.mem_piFinset.mp hx, hcon⟩⟩
  have hsplit := pfOn_le_sum_erase (hard_loopless s) hβC hmono
  have hsplitR : (pfOn s.g.L s.hardEdges (fun e a b => if a = b then s.g.β e.1 e.2 else 1) C : ℝ)
      ≤ ∑ e ∈ onSet s.hardEdges C, (s.g.β e.1 e.2 : ℝ) *
          (pfOn s.g.L s.hardEdges (fun e a b => if a = b then s.g.β e.1 e.2 else 1)
            (C.erase e.1) : ℝ) := by
    exact_mod_cast hsplit
  refine hsplitR.trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum (fun e he => ?_)
  obtain ⟨-, he1, -⟩ := (pf_mem_onSet _ C e).mp he
  -- the colorable bound on `C - e.1`
  set V := C.erase e.1 with hV
  have hcolV : ∃ y : Fin s.g.n → ℕ, (∀ v ∈ V, y v ∈ s.g.L v) ∧
      ∀ f ∈ onSet s.hardEdges V, y f.1 ≠ y f.2 := by
    obtain ⟨y, hy⟩ := proper_erase_nonempty s hvalid hη0 hη1 hCcomp he1
    obtain ⟨hy1, hy2⟩ := mem_proper_iff.mp hy
    refine ⟨y, fun v hv => ?_, hy2⟩
    have := hy1 v
    rwa [if_pos hv] at this
  have hVsub : V ⊆ C := Finset.erase_subset _ _
  have hβV : ∀ f ∈ onSet s.hardEdges V, 0 ≤ s.g.β f.1 f.2 ∧ s.g.β f.1 f.2 ≤ 1 :=
    beta_mem_unit_of_hard s hvalid V
  have hexp := pfOn_le_exp (hard_loopless s) hβV (nbV_hard_card_le s hvalid hη0 hη1 V) hcolV
  rw [pfOn_hard_eq_card] at hexp
  have hβe : (0 : ℝ) ≤ (s.g.β e.1 e.2 : ℝ) := by exact_mod_cast (hβC e he).1
  have hcardV : ((V.card : ℕ) : ℝ) = (C.card : ℝ) - 1 := by
    rw [hV, Finset.card_erase_of_mem he1]
    have : 1 ≤ C.card := Finset.card_pos.mpr ⟨_, he1⟩
    push_cast [Nat.cast_sub this]
    ring
  have hsumV : (∑ f ∈ onSet s.hardEdges V, (s.g.β f.1 f.2 : ℝ)) ≤ (s.sumFactors C : ℝ) := by
    unfold Estimator.Setup.sumFactors
    push_cast
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun f hf => ?_) (fun f hf _ => ?_)
    · obtain ⟨h0, h1, h2⟩ := (pf_mem_onSet _ V f).mp hf
      exact (pf_mem_onSet _ C f).mpr ⟨h0, hVsub h1, hVsub h2⟩
    · exact_mod_cast (hβC f hf).1
  have hexp_mono : Real.exp (((V.card : ℕ) : ℝ) * ∑ f ∈ onSet s.hardEdges V, (s.g.β f.1 f.2 : ℝ))
      ≤ Real.exp (((C.card : ℝ) - 1) * (s.sumFactors C : ℝ)) := by
    apply Real.exp_le_exp.mpr
    rw [hcardV]
    have hc1 : (0 : ℝ) ≤ (C.card : ℝ) - 1 := by
      have : (1 : ℝ) ≤ (C.card : ℝ) := by
        exact_mod_cast Finset.card_pos.mpr ⟨_, he1⟩
      linarith
    exact mul_le_mul_of_nonneg_left hsumV hc1
  have hcard0 : (0 : ℝ) ≤ ((s.proper V).card : ℝ) := Nat.cast_nonneg _
  calc (s.g.β e.1 e.2 : ℝ) *
        (pfOn s.g.L s.hardEdges (fun e a b => if a = b then s.g.β e.1 e.2 else 1) V : ℝ)
      ≤ (s.g.β e.1 e.2 : ℝ) *
          (Real.exp (((V.card : ℕ) : ℝ) * ∑ f ∈ onSet s.hardEdges V, (s.g.β f.1 f.2 : ℝ))
            * ((s.proper V).card : ℝ)) := by
        refine mul_le_mul_of_nonneg_left ?_ hβe
        exact_mod_cast hexp
    _ ≤ (s.g.β e.1 e.2 : ℝ) *
          (Real.exp (((C.card : ℝ) - 1) * (s.sumFactors C : ℝ)) * ((s.proper V).card : ℝ)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hexp_mono hcard0) hβe
    _ = Real.exp (((C.card : ℝ) - 1) * (s.sumFactors C : ℝ))
          * ((s.g.β e.1 e.2 : ℝ) * ((s.proper V).card : ℝ)) := by ring

end Forest.Est
