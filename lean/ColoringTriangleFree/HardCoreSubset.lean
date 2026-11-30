import ColoringFiveQuarters.HardCoreSAW
import ColoringFiveQuarters.GhostLift

/-!
# Subset form of the hard-core model and the deletion recursion

De-privatised copies of the "subset hard-core" machinery of
`ColoringFiveQuarters.HardCoreSAW` (which is `private` there):

* `subZ`, `occOdds`, `xiVal` (occupation probability), `subInf` (influence) for the hard-core
  measure on `F[S]`, `S : Finset V`, with activities `lam : V → ℝ`;
* `occOdds_recursion`: `T(ω) = λ ∏_i (1 + T(ω_i))⁻¹` along any ordering of the neighbours;
* `subInf_recursion`: `Ψ_S(v → u) = -∑_i p(ω_i) Ψ_{S_i}(w_i → u)` (chain rule);
* `rowSum_le_step`: `R(ω) ≤ ∑_i p(ω_i) (1 + R(ω_i))`;
* `hcInf_eq_subInf`: bridge to the influence `hcInf` on the induced graph `F.induce U`;
* invariance of the hard-core quantities under graph isomorphism (copied from
  `ColoringFiveQuarters.GhostLift`).
-/

set_option linter.unusedSectionVars false

open scoped BigOperators
open Finset
open ColoringFiveQuarters

namespace ColoringTriangleFree

section SubsetHardCore

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Independent sets of `F` contained in `S : Finset V`. -/
def indepSub (F : SimpleGraph V) [DecidableRel F.Adj] (S : Finset V) : Finset (Finset V) :=
  S.powerset.filter (IsIndep F)

lemma mem_indepSub {F : SimpleGraph V} [DecidableRel F.Adj] {S I : Finset V} :
    I ∈ indepSub F S ↔ I ⊆ S ∧ IsIndep F I := by
  simp [indepSub, Finset.mem_powerset]

lemma empty_mem_indepSub (F : SimpleGraph V) [DecidableRel F.Adj] (S : Finset V) :
    (∅ : Finset V) ∈ indepSub F S := by
  simp [mem_indepSub, IsIndep]

/-- Subset hard-core partition function `Z_{F[S]}(λ)`. -/
noncomputable def subZ (F : SimpleGraph V) [DecidableRel F.Adj]
    (S : Finset V) (lam : V → ℝ) : ℝ :=
  ∑ I ∈ indepSub F S, ∏ w ∈ I, lam w

/-- Contribution to `Z_{F[S]}(λ)` from independent sets containing `v`. -/
noncomputable def subZIn (F : SimpleGraph V) [DecidableRel F.Adj]
    (S : Finset V) (lam : V → ℝ) (v : V) : ℝ :=
  ∑ I ∈ (indepSub F S).filter (fun I => v ∈ I), ∏ w ∈ I, lam w

/-- Contribution to `Z_{F[S]}(λ)` from independent sets avoiding `v`. -/
noncomputable def subZOut (F : SimpleGraph V) [DecidableRel F.Adj]
    (S : Finset V) (lam : V → ℝ) (v : V) : ℝ :=
  ∑ I ∈ (indepSub F S).filter (fun I => v ∉ I), ∏ w ∈ I, lam w

/-- Occupation odds `T_{F[S]}(v) = Z(v ∈ I) / Z(v ∉ I)`. -/
noncomputable def occOdds (F : SimpleGraph V) [DecidableRel F.Adj]
    (S : Finset V) (lam : V → ℝ) (v : V) : ℝ :=
  subZIn F S lam v / subZOut F S lam v

/-- Marginal occupation probability `ξ_{F[S]}(v) = T / (1 + T)`. -/
noncomputable def xiVal (F : SimpleGraph V) [DecidableRel F.Adj]
    (S : Finset V) (lam : V → ℝ) (v : V) : ℝ :=
  occOdds F S lam v / (1 + occOdds F S lam v)

/-- Influence `Ψ_{F[S]}(v → u)` in subset form. -/
noncomputable def subInf (F : SimpleGraph V) [DecidableRel F.Adj]
    (S : Finset V) (lam : V → ℝ) (v u : V) : ℝ :=
  (∑ I ∈ (indepSub F S).filter (fun I => v ∈ I ∧ u ∈ I), ∏ w ∈ I, lam w) / subZIn F S lam v
  - (∑ I ∈ (indepSub F S).filter (fun I => v ∉ I ∧ u ∈ I), ∏ w ∈ I, lam w) / subZOut F S lam v

/-- Single-site multiplicative activity perturbation `λ_u ↦ λ_u e^t`. -/
noncomputable def perturb (lam : V → ℝ) (u : V) (t : ℝ) : V → ℝ :=
  Function.update lam u (lam u * Real.exp t)

omit [Fintype V] in
lemma perturb_zero (lam : V → ℝ) (u : V) : perturb lam u 0 = lam := by
  ext w
  by_cases hw : w = u
  · subst hw; simp [perturb]
  · simp [perturb, hw]

omit [Fintype V] in
lemma perturb_pos {S : Finset V} {lam : V → ℝ}
    (hlam : ∀ w ∈ S, 0 < lam w) (u : V) (t : ℝ) :
    ∀ w ∈ S, 0 < perturb lam u t w := by
  intro w hw
  by_cases hwu : w = u
  · subst hwu; simp only [perturb, Function.update_self]
    exact mul_pos (hlam w hw) (Real.exp_pos t)
  · simp only [perturb, Function.update_of_ne hwu]
    exact hlam w hw

lemma subZ_eq_add (F : SimpleGraph V) [DecidableRel F.Adj]
    (S : Finset V) (lam : V → ℝ) (v : V) :
    subZ F S lam = subZIn F S lam v + subZOut F S lam v := by
  unfold subZ subZIn subZOut
  exact (Finset.sum_filter_add_sum_filter_not (indepSub F S) (fun I => v ∈ I) _).symm

lemma subZOut_eq (F : SimpleGraph V) [DecidableRel F.Adj]
    (S : Finset V) (lam : V → ℝ) (v : V) :
    subZOut F S lam v = subZ F (S.erase v) lam := by
  unfold subZOut subZ
  congr 1
  ext I
  simp only [Finset.mem_filter, mem_indepSub, Finset.subset_erase]
  tauto

lemma subZIn_eq (F : SimpleGraph V) [DecidableRel F.Adj]
    (S : Finset V) (lam : V → ℝ) {v : V} (hv : v ∈ S) :
    subZIn F S lam v = lam v * subZ F (S \ insert v (F.neighborFinset v)) lam := by
  unfold subZIn subZ
  rw [Finset.mul_sum]
  refine Finset.sum_bij (fun I _ => I.erase v) ?_ ?_ ?_ ?_
  · intro I hI
    simp only [Finset.mem_filter, mem_indepSub] at hI
    rw [mem_indepSub]
    refine ⟨?_, fun a ha b hb => hI.1.2 a (Finset.mem_of_mem_erase ha) b (Finset.mem_of_mem_erase hb)⟩
    intro u hu
    rw [Finset.mem_sdiff, Finset.mem_insert, SimpleGraph.mem_neighborFinset]
    refine ⟨hI.1.1 (Finset.mem_of_mem_erase hu), ?_⟩
    rintro (rfl | hvu)
    · exact (Finset.mem_erase.mp hu).1 rfl
    · exact hI.1.2 v hI.2 u (Finset.mem_of_mem_erase hu) hvu
  · intro I₁ hI₁ I₂ hI₂ hEq
    have hv1 : v ∈ I₁ := (Finset.mem_filter.mp hI₁).2
    have hv2 : v ∈ I₂ := (Finset.mem_filter.mp hI₂).2
    rw [← Finset.insert_erase hv1, ← Finset.insert_erase hv2, hEq]
  · intro J hJ
    rw [mem_indepSub] at hJ
    have hvJ : v ∉ J := fun hvJ => by
      have := (Finset.mem_sdiff.mp (hJ.1 hvJ)).2
      exact this (Finset.mem_insert_self v _)
    refine ⟨insert v J, ?_, Finset.erase_insert hvJ⟩
    rw [Finset.mem_filter, mem_indepSub]
    refine ⟨⟨Finset.insert_subset hv (Finset.Subset.trans hJ.1 Finset.sdiff_subset), ?_⟩,
      Finset.mem_insert_self v J⟩
    intro a ha b hb
    rcases Finset.mem_insert.mp ha with rfl | haJ <;>
      rcases Finset.mem_insert.mp hb with rfl | hbJ
    · exact F.loopless.irrefl _
    · intro hab
      have := (Finset.mem_sdiff.mp (hJ.1 hbJ)).2
      exact this (Finset.mem_insert_of_mem ((F.mem_neighborFinset a b).mpr hab))
    · intro hab
      have := (Finset.mem_sdiff.mp (hJ.1 haJ)).2
      exact this (Finset.mem_insert_of_mem ((F.mem_neighborFinset b a).mpr hab.symm))
    · exact hJ.2 a haJ b hbJ
  · intro I hI
    have hvI : v ∈ I := (Finset.mem_filter.mp hI).2
    exact (Finset.mul_prod_erase I lam hvI).symm

lemma subZ_pos (F : SimpleGraph V) [DecidableRel F.Adj]
    {S : Finset V} {lam : V → ℝ} (hlam : ∀ w ∈ S, 0 < lam w) :
    0 < subZ F S lam := by
  unfold subZ
  have hle : (∏ w ∈ (∅ : Finset V), lam w) ≤ ∑ I ∈ indepSub F S, ∏ w ∈ I, lam w :=
    Finset.single_le_sum (f := fun I => ∏ w ∈ I, lam w)
      (fun I hI => Finset.prod_nonneg fun w hw => (hlam w ((mem_indepSub.mp hI).1 hw)).le)
      (empty_mem_indepSub F S)
  simp only [Finset.prod_empty] at hle
  linarith

lemma subZOut_pos (F : SimpleGraph V) [DecidableRel F.Adj]
    {S : Finset V} {lam : V → ℝ} (hlam : ∀ w ∈ S, 0 < lam w) (v : V) :
    0 < subZOut F S lam v := by
  rw [subZOut_eq]
  exact subZ_pos F fun w hw => hlam w (Finset.mem_of_mem_erase hw)

lemma subZIn_pos (F : SimpleGraph V) [DecidableRel F.Adj]
    {S : Finset V} {lam : V → ℝ} (hlam : ∀ w ∈ S, 0 < lam w) {v : V} (hv : v ∈ S) :
    0 < subZIn F S lam v := by
  rw [subZIn_eq F S lam hv]
  exact mul_pos (hlam v hv) (subZ_pos F fun w hw => hlam w (Finset.mem_sdiff.mp hw).1)

lemma occOdds_pos (F : SimpleGraph V) [DecidableRel F.Adj]
    {S : Finset V} {lam : V → ℝ} (hlam : ∀ w ∈ S, 0 < lam w) {v : V} (hv : v ∈ S) :
    0 < occOdds F S lam v :=
  div_pos (subZIn_pos F hlam hv) (subZOut_pos F hlam v)

lemma xiVal_pos (F : SimpleGraph V) [DecidableRel F.Adj]
    {S : Finset V} {lam : V → ℝ} (hlam : ∀ w ∈ S, 0 < lam w) {v : V} (hv : v ∈ S) :
    0 < xiVal F S lam v := by
  have hT := occOdds_pos F hlam hv
  unfold xiVal
  exact div_pos hT (by linarith)

lemma xiVal_le_occOdds (F : SimpleGraph V) [DecidableRel F.Adj]
    {S : Finset V} {lam : V → ℝ} (hlam : ∀ w ∈ S, 0 < lam w) {v : V} (hv : v ∈ S) :
    xiVal F S lam v ≤ occOdds F S lam v := by
  have hT := occOdds_pos F hlam hv
  unfold xiVal
  rw [div_le_iff₀ (by linarith)]
  nlinarith

lemma one_add_occOdds (F : SimpleGraph V) [DecidableRel F.Adj]
    {S : Finset V} {lam : V → ℝ} (hlam : ∀ w ∈ S, 0 < lam w) (v : V) :
    1 + occOdds F S lam v = subZ F S lam / subZ F (S.erase v) lam := by
  unfold occOdds
  have hOutPos := subZOut_pos F hlam v
  rw [← subZOut_eq, subZ_eq_add F S lam v]
  field_simp [hOutPos.ne']
  ring

/-- Helper: `ws.get i` belongs to `S \ insert v (ws.take i.1).toFinset`. -/
lemma get_mem_step_set (F : SimpleGraph V) [DecidableRel F.Adj]
    {S : Finset V} {v : V} {ws : List V} (hnd : ws.Nodup)
    (hws : ws.toFinset = F.neighborFinset v ∩ S) (i : Fin ws.length) :
    ws.get i ∈ S \ insert v (ws.take i.1).toFinset := by
  have hmem : ws.get i ∈ F.neighborFinset v ∩ S := by
    rw [← hws, List.mem_toFinset]; exact List.get_mem ws i
  rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset] at hmem
  rw [Finset.mem_sdiff, Finset.mem_insert, List.mem_toFinset]
  refine ⟨hmem.2, ?_⟩
  rintro (heq | htake)
  · exact F.loopless.irrefl v (heq ▸ hmem.1)
  · rw [List.mem_iff_getElem] at htake
    rcases htake with ⟨k, hk, hget⟩
    have hk' : k < i.1 := by
      have := List.length_take_le i.1 ws; omega
    have hklt : k < ws.length := by omega
    have hget' : ws[k]'hklt = ws[i.1]'i.2 := by
      simpa [List.getElem_take] using hget
    have hki : k = i.1 := (List.Nodup.getElem_inj_iff hnd).mp hget'
    omega

omit [Fintype V] in
/-- Helper: erasing `ws.get i` advances `S \ insert v (ws.take i).toFinset` by one step. -/
lemma erase_step_set {S : Finset V} {v : V} {ws : List V} (i : Fin ws.length) :
    (S \ insert v (ws.take i.1).toFinset).erase (ws.get i) =
      S \ insert v (ws.take (i.1 + 1)).toFinset := by
  have htake : ws.take (i.1 + 1) = ws.take i.1 ++ [ws.get i] := by
    exact List.take_succ_eq_append_getElem i.2
  ext u
  simp only [Finset.mem_erase, Finset.mem_sdiff, Finset.mem_insert, List.mem_toFinset,
    htake, List.mem_append, List.mem_singleton]
  tauto

/-- Deletion recursion for hard-core occupation odds `T_{F[S]}(v)`. -/
lemma occOdds_recursion (F : SimpleGraph V) [DecidableRel F.Adj]
    {S : Finset V} {lam : V → ℝ} (hlam : ∀ w ∈ S, 0 < lam w)
    {v : V} (hv : v ∈ S) {ws : List V} (_hnd : ws.Nodup)
    (hws : ws.toFinset = F.neighborFinset v ∩ S) :
    occOdds F S lam v =
      lam v * ∏ i : Fin ws.length,
        (1 + occOdds F (S \ insert v (ws.take i.1).toFinset) lam (ws.get i))⁻¹ := by
  let Tset : ℕ → Finset V := fun k => S \ insert v (ws.take k).toFinset
  have hZpos : ∀ k, 0 < subZ F (Tset k) lam := fun k =>
    subZ_pos F fun w hw => hlam w (Finset.mem_sdiff.mp hw).1
  -- Telescoping product of `1 + occOdds`
  have htele : ∀ n (hn : n ≤ ws.length),
      ∏ i : Fin n, (1 + occOdds F (Tset i.1) lam (ws.get ⟨i.1, lt_of_lt_of_le i.2 hn⟩)) =
        subZ F (Tset 0) lam / subZ F (Tset n) lam := by
    intro n
    induction n with
    | zero =>
      intro _
      simp [div_self (hZpos 0).ne']
    | succ k ih =>
      intro hkn
      rw [Fin.prod_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      rw [ih (Nat.le_of_succ_le hkn)]
      have hstep := one_add_occOdds F (S := Tset k)
        (fun w hw => hlam w (Finset.mem_sdiff.mp hw).1)
        (ws.get ⟨k, hkn⟩)
      have herase : (Tset k).erase (ws.get ⟨k, hkn⟩) = Tset (k + 1) :=
        erase_step_set ⟨k, hkn⟩
      rw [hstep, herase]
      have hZk : subZ F (Tset k) lam ≠ 0 := (hZpos k).ne'
      have hZk1 : subZ F (Tset (k + 1)) lam ≠ 0 := (hZpos (k + 1)).ne'
      field_simp [hZk, hZk1]
  have hprod := htele ws.length le_rfl
  have hT0 : Tset 0 = S.erase v := by
    ext u; simp [Tset, Finset.mem_erase, Finset.mem_sdiff, and_comm]
  have hTlen : Tset ws.length = S \ insert v (F.neighborFinset v) := by
    ext u
    simp only [Tset, List.take_length, hws, Finset.mem_sdiff, Finset.mem_insert,
      Finset.mem_inter]
    tauto
  rw [Finset.prod_inv_distrib, hprod, hT0, hTlen, inv_div]
  unfold occOdds
  rw [subZIn_eq F S lam hv, subZOut_eq, mul_div_assoc]

/-- Exponential upper bound `T_{F[S]}(v) ≤ λ_v exp(-∑ ξ_i)` and `T_{F[S]}(v) ≤ λ_v`. -/
lemma occOdds_le_lam_exp (F : SimpleGraph V) [DecidableRel F.Adj]
    {S : Finset V} {lam : V → ℝ} (hlam : ∀ w ∈ S, 0 < lam w)
    {v : V} (hv : v ∈ S) {ws : List V} (hnd : ws.Nodup)
    (hws : ws.toFinset = F.neighborFinset v ∩ S) :
    occOdds F S lam v ≤
      lam v * Real.exp (- ∑ i : Fin ws.length,
        xiVal F (S \ insert v (ws.take i.1).toFinset) lam (ws.get i)) := by
  rw [occOdds_recursion F hlam hv hnd hws, ← Finset.sum_neg_distrib, Real.exp_sum]
  refine mul_le_mul_of_nonneg_left ?_ (hlam v hv).le
  refine Finset.prod_le_prod (fun i _ => ?_) (fun i _ => ?_)
  · have hmem := get_mem_step_set F hnd hws i
    have hT := occOdds_pos F (fun w hw => hlam w (Finset.mem_sdiff.mp hw).1) hmem
    exact inv_nonneg.mpr (by linarith)
  · have hmem := get_mem_step_set F hnd hws i
    have hT := occOdds_pos F (fun w hw => hlam w (Finset.mem_sdiff.mp hw).1) hmem
    set T := occOdds F (S \ insert v (ws.take i.1).toFinset) lam (ws.get i)
    have h1 : (1 + T)⁻¹ = -(T / (1 + T)) + 1 := by
      field_simp [show (1 + T : ℝ) ≠ 0 by linarith]; ring
    have h2 : -(T / (1 + T)) + 1 ≤ Real.exp (-(T / (1 + T))) := Real.add_one_le_exp _
    rw [← h1] at h2
    exact h2

lemma occOdds_le_lam (F : SimpleGraph V) [DecidableRel F.Adj]
    {S : Finset V} {lam : V → ℝ} (hlam : ∀ w ∈ S, 0 < lam w)
    {v : V} (hv : v ∈ S) :
    occOdds F S lam v ≤ lam v := by
  let ws := (F.neighborFinset v ∩ S).toList
  have hnd : ws.Nodup := Finset.nodup_toList _
  have hws : ws.toFinset = F.neighborFinset v ∩ S := Finset.toList_toFinset _
  have h1 := occOdds_le_lam_exp F hlam hv hnd hws
  have hsum_nonneg : 0 ≤ ∑ i : Fin ws.length,
      xiVal F (S \ insert v (ws.take i.1).toFinset) lam (ws.get i) :=
    Finset.sum_nonneg fun i _ =>
      (xiVal_pos F (fun w hw => hlam w (Finset.mem_sdiff.mp hw).1)
        (get_mem_step_set F hnd hws i)).le
  have hexp_le : Real.exp (- ∑ i : Fin ws.length,
      xiVal F (S \ insert v (ws.take i.1).toFinset) lam (ws.get i)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by linarith)
  calc occOdds F S lam v
      ≤ lam v * Real.exp (- ∑ i : Fin ws.length,
          xiVal F (S \ insert v (ws.take i.1).toFinset) lam (ws.get i)) := h1
    _ ≤ lam v * 1 := mul_le_mul_of_nonneg_left hexp_le (hlam v hv).le
    _ = lam v := mul_one _

/-- 1D derivative of any filtered subset partition function under `λ_u ↦ λ_u e^t` at `t = 0`. -/
lemma hasDerivAt_subZ_filter (F : SimpleGraph V) [DecidableRel F.Adj]
    (S : Finset V) (lam : V → ℝ) (u : V) (P : Finset V → Prop) [DecidablePred P] :
    HasDerivAt
      (fun t => ∑ I ∈ (indepSub F S).filter P, ∏ w ∈ I, perturb lam u t w)
      (∑ I ∈ (indepSub F S).filter (fun I => P I ∧ u ∈ I), ∏ w ∈ I, lam w)
      0 := by
  have hterm : ∀ I ∈ (indepSub F S).filter P,
      HasDerivAt (fun t => ∏ w ∈ I, perturb lam u t w)
        (if u ∈ I then ∏ w ∈ I, lam w else 0) 0 := by
    intro I _
    by_cases hu : u ∈ I
    · simp only [hu, ↓reduceIte]
      have hfun : (fun t => ∏ w ∈ I, perturb lam u t w) =
          (fun t => (∏ w ∈ I, lam w) * Real.exp t) := by
        ext t
        rw [← Finset.mul_prod_erase I (perturb lam u t) hu,
          ← Finset.mul_prod_erase I lam hu]
        simp only [perturb, Function.update_self]
        have hrest : ∏ w ∈ I.erase u, Function.update lam u (lam u * Real.exp t) w =
            ∏ w ∈ I.erase u, lam w :=
          Finset.prod_congr rfl fun w hw => Function.update_of_ne (Finset.mem_erase.mp hw).1 _ _
        rw [hrest]; ring
      rw [hfun]
      simpa using (Real.hasDerivAt_exp 0).const_mul (∏ w ∈ I, lam w)
    · simp only [hu, ↓reduceIte]
      have hfun : (fun t => ∏ w ∈ I, perturb lam u t w) = fun _ => ∏ w ∈ I, lam w := by
        ext t
        refine Finset.prod_congr rfl fun w hw => ?_
        simp only [perturb]
        exact Function.update_of_ne (fun (heq : w = u) => hu (heq ▸ hw)) _ _
      rw [hfun]
      exact hasDerivAt_const 0 _
  have hsum := HasDerivAt.fun_sum hterm
  have hval :
      ∑ I ∈ (indepSub F S).filter P, (if u ∈ I then ∏ w ∈ I, lam w else 0) =
      ∑ I ∈ (indepSub F S).filter (fun I => P I ∧ u ∈ I), ∏ w ∈ I, lam w := by
    rw [← Finset.sum_filter, Finset.filter_filter]
  simpa [hval] using hsum

/-- 1D derivative of `log T_{F[S]}(v)` with respect to `log λ_u` at `t = 0` equals `subInf`. -/
lemma hasDerivAt_log_occOdds (F : SimpleGraph V) [DecidableRel F.Adj]
    {S : Finset V} {lam : V → ℝ} (hlam : ∀ w ∈ S, 0 < lam w)
    {v : V} (hv : v ∈ S) (u : V) :
    HasDerivAt (fun t => Real.log (occOdds F S (perturb lam u t) v))
      (subInf F S lam v u) 0 := by
  have hIn := hasDerivAt_subZ_filter F S lam u (fun I => v ∈ I)
  have hOut := hasDerivAt_subZ_filter F S lam u (fun I => v ∉ I)
  have hInPos : subZIn F S (perturb lam u 0) v ≠ 0 := by
    rw [perturb_zero]; exact (subZIn_pos F hlam hv).ne'
  have hOutPos : subZOut F S (perturb lam u 0) v ≠ 0 := by
    rw [perturb_zero]; exact (subZOut_pos F hlam v).ne'
  have hlogIn := hIn.log hInPos
  have hlogOut := hOut.log hOutPos
  have hsub := hlogIn.fun_sub hlogOut
  have hfun : (fun t => Real.log (occOdds F S (perturb lam u t) v)) =
      fun t => Real.log (subZIn F S (perturb lam u t) v) -
        Real.log (subZOut F S (perturb lam u t) v) := by
    ext t
    have hlamt := perturb_pos hlam u t
    unfold occOdds
    exact Real.log_div (subZIn_pos F hlamt hv).ne' (subZOut_pos F hlamt v).ne'
  rw [hfun]
  rw [perturb_zero] at hsub
  exact hsub

/-- Chain-rule recursion for `subInf` along a neighbor deletion ordering `ws`. -/
lemma subInf_recursion (F : SimpleGraph V) [DecidableRel F.Adj]
    {S : Finset V} {lam : V → ℝ} (hlam : ∀ w ∈ S, 0 < lam w)
    {v : V} (hv : v ∈ S) {u : V} (huv : u ≠ v)
    {ws : List V} (hnd : ws.Nodup) (hws : ws.toFinset = F.neighborFinset v ∩ S) :
    subInf F S lam v u =
      - ∑ i : Fin ws.length,
          xiVal F (S \ insert v (ws.take i.1).toFinset) lam (ws.get i) *
          subInf F (S \ insert v (ws.take i.1).toFinset) lam (ws.get i) u := by
  have hLHS := hasDerivAt_log_occOdds F hlam hv u
  -- Derivative of each `log (1 + T_i(t))` term
  have hterm : ∀ i : Fin ws.length,
      HasDerivAt
        (fun t => Real.log (1 + occOdds F (S \ insert v (ws.take i.1).toFinset) (perturb lam u t) (ws.get i)))
        (xiVal F (S \ insert v (ws.take i.1).toFinset) lam (ws.get i) *
          subInf F (S \ insert v (ws.take i.1).toFinset) lam (ws.get i) u)
        0 := by
    intro i
    let Si := S \ insert v (ws.take i.1).toFinset
    let wi := ws.get i
    have hmem : wi ∈ Si := get_mem_step_set F hnd hws i
    have hlami : ∀ w ∈ Si, 0 < lam w := fun w hw => hlam w (Finset.mem_sdiff.mp hw).1
    have hlogT : HasDerivAt (fun t => Real.log (occOdds F Si (perturb lam u t) wi))
        (subInf F Si lam wi u) 0 :=
      hasDerivAt_log_occOdds F hlami hmem u
    have hT : HasDerivAt (fun t => occOdds F Si (perturb lam u t) wi)
        (occOdds F Si lam wi * subInf F Si lam wi u) 0 := by
      have hexp := hlogT.exp
      have hfun : (fun t => Real.exp (Real.log (occOdds F Si (perturb lam u t) wi))) =
          fun t => occOdds F Si (perturb lam u t) wi := by
        ext t
        exact Real.exp_log (occOdds_pos F (perturb_pos hlami u t) hmem)
      rw [hfun] at hexp
      have h0 : Real.exp (Real.log (occOdds F Si (perturb lam u 0) wi)) = occOdds F Si lam wi := by
        rw [perturb_zero, Real.exp_log (occOdds_pos F hlami hmem)]
      rw [h0] at hexp
      exact hexp
    have h1T : HasDerivAt (fun t => 1 + occOdds F Si (perturb lam u t) wi)
        (occOdds F Si lam wi * subInf F Si lam wi u) 0 := by
      have h := (hasDerivAt_const (0 : ℝ) (1 : ℝ)).fun_add hT
      simpa only [zero_add] using h
    have h1Tne : (1 + occOdds F Si (perturb lam u 0) wi) ≠ 0 := by
      rw [perturb_zero]; linarith [occOdds_pos F hlami hmem]
    have hlog1T := h1T.log h1Tne
    have hderiv_eq :
        occOdds F Si lam wi * subInf F Si lam wi u / (1 + occOdds F Si (perturb lam u 0) wi) =
        xiVal F Si lam wi * subInf F Si lam wi u := by
      rw [perturb_zero]; unfold xiVal; ring
    rw [hderiv_eq] at hlog1T
    exact hlog1T
  -- Derivative of `log (perturb lam u t v) - ∑ log (1 + T_i(t))`
  have hconst_lam : HasDerivAt (fun t => Real.log (perturb lam u t v)) 0 0 := by
    have hfun : (fun t => Real.log (perturb lam u t v)) = fun _ => Real.log (lam v) := by
      ext t; simp [perturb, huv.symm]
    rw [hfun]
    exact hasDerivAt_const 0 _
  have hRHS :
      HasDerivAt
        (fun t => Real.log (perturb lam u t v) -
          ∑ i : Fin ws.length,
            Real.log (1 + occOdds F (S \ insert v (ws.take i.1).toFinset) (perturb lam u t) (ws.get i)))
        (- ∑ i : Fin ws.length,
            xiVal F (S \ insert v (ws.take i.1).toFinset) lam (ws.get i) *
            subInf F (S \ insert v (ws.take i.1).toFinset) lam (ws.get i) u)
        0 := by
    have h := hconst_lam.fun_sub (HasDerivAt.fun_sum (u := Finset.univ) fun i _ => hterm i)
    simpa only [zero_sub] using h
  -- The two functions agree everywhere on ℝ
  have hfun_eq :
      (fun t => Real.log (occOdds F S (perturb lam u t) v)) =
      (fun t => Real.log (perturb lam u t v) -
        ∑ i : Fin ws.length,
          Real.log (1 + occOdds F (S \ insert v (ws.take i.1).toFinset) (perturb lam u t) (ws.get i))) := by
    ext t
    have hlamt := perturb_pos hlam u t
    rw [occOdds_recursion F hlamt hv hnd hws]
    have hprod_ne :
        (∏ i : Fin ws.length,
          (1 + occOdds F (S \ insert v (ws.take i.1).toFinset) (perturb lam u t) (ws.get i))⁻¹) ≠ 0 := by
      refine Finset.prod_ne_zero_iff.mpr fun i _ => ?_
      have hmem := get_mem_step_set F hnd hws i
      have hTi := occOdds_pos F (fun w hw => hlamt w (Finset.mem_sdiff.mp hw).1) hmem
      exact inv_ne_zero (by linarith)
    rw [Real.log_mul (hlamt v hv).ne' hprod_ne, Finset.prod_inv_distrib, Real.log_inv]
    rw [Real.log_prod fun i _ => by
      have hmem := get_mem_step_set F hnd hws i
      have hTi := occOdds_pos F (fun w hw => hlamt w (Finset.mem_sdiff.mp hw).1) hmem
      linarith]
    ring
  rw [hfun_eq] at hLHS
  exact hLHS.unique hRHS

lemma subInf_self (F : SimpleGraph V) [DecidableRel F.Adj]
    {S : Finset V} {lam : V → ℝ} (hlam : ∀ w ∈ S, 0 < lam w) {v : V} (hv : v ∈ S) :
    subInf F S lam v v = 1 := by
  unfold subInf
  have h1 : (indepSub F S).filter (fun I => v ∈ I ∧ v ∈ I) =
      (indepSub F S).filter (fun I => v ∈ I) := by
    ext I; simp
  have h2 : (indepSub F S).filter (fun I => v ∉ I ∧ v ∈ I) = ∅ := by
    ext I; simp
  rw [h1, h2, Finset.sum_empty, zero_div, sub_zero]
  exact div_self (subZIn_pos F hlam hv).ne'

lemma subInf_eq_zero_of_not_mem (F : SimpleGraph V) [DecidableRel F.Adj]
    {S : Finset V} (lam : V → ℝ) (v : V) {u : V} (hu : u ∉ S) :
    subInf F S lam v u = 0 := by
  unfold subInf
  have h1 : (indepSub F S).filter (fun I => v ∈ I ∧ u ∈ I) = ∅ := by
    ext I; simp only [Finset.mem_filter, mem_indepSub, Finset.notMem_empty, iff_false]
    rintro ⟨⟨hIS, _⟩, _, huI⟩
    exact hu (hIS huI)
  have h2 : (indepSub F S).filter (fun I => v ∉ I ∧ u ∈ I) = ∅ := by
    ext I; simp only [Finset.mem_filter, mem_indepSub, Finset.notMem_empty, iff_false]
    rintro ⟨⟨hIS, _⟩, _, huI⟩
    exact hu (hIS huI)
  simp [h1, h2]


/-- Total absolute influence row sum from `v` within `S`. -/
noncomputable def rowSum (F : SimpleGraph V) [DecidableRel F.Adj]
    (S : Finset V) (lam : V → ℝ) (v : V) : ℝ :=
  ∑ u ∈ S.erase v, |subInf F S lam v u|

lemma rowSum_le_step (F : SimpleGraph V) [DecidableRel F.Adj]
    {S : Finset V} {lam : V → ℝ} (hlam : ∀ w ∈ S, 0 < lam w)
    {v : V} (hv : v ∈ S) {ws : List V} (hnd : ws.Nodup)
    (hws : ws.toFinset = F.neighborFinset v ∩ S) :
    rowSum F S lam v ≤
      ∑ i : Fin ws.length,
        xiVal F (S \ insert v (ws.take i.1).toFinset) lam (ws.get i) *
          (1 + rowSum F (S \ insert v (ws.take i.1).toFinset) lam (ws.get i)) := by
  unfold rowSum
  calc
    ∑ u ∈ S.erase v, |subInf F S lam v u|
        ≤ ∑ u ∈ S.erase v,
            ∑ i : Fin ws.length,
              xiVal F (S \ insert v (ws.take i.1).toFinset) lam (ws.get i) *
                |subInf F (S \ insert v (ws.take i.1).toFinset) lam (ws.get i) u| := by
          refine Finset.sum_le_sum fun u hu => ?_
          have huv : u ≠ v := (Finset.mem_erase.mp hu).1
          rw [subInf_recursion F hlam hv huv hnd hws, abs_neg]
          refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun i _ => ?_)
          have hmem := get_mem_step_set F hnd hws i
          have hxi := xiVal_pos F (fun w hw => hlam w (Finset.mem_sdiff.mp hw).1) hmem
          rw [abs_mul, abs_of_pos hxi]
    _ = ∑ i : Fin ws.length,
          xiVal F (S \ insert v (ws.take i.1).toFinset) lam (ws.get i) *
            ∑ u ∈ S.erase v, |subInf F (S \ insert v (ws.take i.1).toFinset) lam (ws.get i) u| := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
    _ = ∑ i : Fin ws.length,
          xiVal F (S \ insert v (ws.take i.1).toFinset) lam (ws.get i) *
            (1 + ∑ u ∈ (S \ insert v (ws.take i.1).toFinset).erase (ws.get i),
              |subInf F (S \ insert v (ws.take i.1).toFinset) lam (ws.get i) u|) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          congr 1
          let Si := S \ insert v (ws.take i.1).toFinset
          let wi := ws.get i
          have hsub : Si ⊆ S.erase v := by
            intro u hu
            rw [Finset.mem_sdiff, Finset.mem_insert] at hu
            exact Finset.mem_erase.mpr ⟨fun h => hu.2 (Or.inl h), hu.1⟩
          have hsum_sub :
              ∑ u ∈ S.erase v, |subInf F Si lam wi u| = ∑ u ∈ Si, |subInf F Si lam wi u| :=
            (Finset.sum_subset hsub fun u _ hu => by
              rw [subInf_eq_zero_of_not_mem F lam wi hu, abs_zero]).symm
          have hmem : wi ∈ Si := get_mem_step_set F hnd hws i
          have hlami : ∀ w ∈ Si, 0 < lam w := fun w hw => hlam w (Finset.mem_sdiff.mp hw).1
          rw [hsum_sub, ← Finset.add_sum_erase _ _ hmem, subInf_self F hlami hmem, abs_one]


/-- Bridge between `hcInf` on `F.induce (U : Set V)` and `subInf` on `U : Finset V`. -/
lemma hcInf_eq_subInf
    (F : SimpleGraph V) [DecidableRel F.Adj] (U : Finset V)
    (lam : {u // u ∈ U} → ℝ) (hlam : ∀ u, 0 < lam u)
    (r u : {u // u ∈ U}) (hru : r ≠ u) :
    let lamExt : V → ℝ := fun x => if hx : x ∈ U then lam ⟨x, hx⟩ else 1
    hcInf (F.induce (U : Set V)) lam r u = subInf F U lamExt r.1 u.1 := by
  intro lamExt
  let H := F.induce (U : Set V)
  let emb : {x // x ∈ U} ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
  -- Bijection between indepSets H and indepSub F U
  have hsum_eq : ∀ (P : Finset {x // x ∈ U} → Prop) [DecidablePred P]
      (Q : Finset V → Prop) [DecidablePred Q]
      (_hPQ : ∀ I : Finset {x // x ∈ U}, P I ↔ Q (I.map emb)),
      ∑ I ∈ indepSets H, (if P I then hcWeight lam I else 0) =
      ∑ J ∈ (indepSub F U).filter Q, ∏ w ∈ J, lamExt w := by
    intro P _ Q _ hPQ
    rw [← Finset.sum_filter]
    refine Finset.sum_bij (fun I _ => I.map emb) ?_ ?_ ?_ ?_
    · intro I hI
      simp only [Finset.mem_filter, indepSets, Finset.mem_univ, true_and, mem_indepSub] at hI ⊢
      refine ⟨⟨fun x hx => ?_, fun a ha b hb => ?_⟩, (hPQ I).mp hI.2⟩
      · rcases Finset.mem_map.mp hx with ⟨y, _, rfl⟩; exact y.2
      · rcases Finset.mem_map.mp ha with ⟨a', ha', rfl⟩
        rcases Finset.mem_map.mp hb with ⟨b', hb', rfl⟩
        exact hI.1 a' ha' b' hb'
    · intro I₁ _ I₂ _ h
      exact Finset.map_injective emb h
    · intro J hJ
      simp only [Finset.mem_filter, mem_indepSub] at hJ
      let embJ : {x // x ∈ J} ↪ {x // x ∈ U} :=
        ⟨fun x => ⟨x.1, hJ.1.1 x.2⟩, fun a b h =>
          Subtype.ext (congrArg (fun y : {x // x ∈ U} => y.1) h)⟩
      let I : Finset {x // x ∈ U} := J.attach.map embJ
      have hImap : I.map emb = J := by
        ext x
        simp only [I, embJ, emb, Finset.mem_map, Finset.mem_attach, true_and,
          Function.Embedding.coeFn_mk]
        constructor
        · rintro ⟨_, ⟨⟨a, ha⟩, rfl⟩, rfl⟩; exact ha
        · intro hx; exact ⟨⟨x, hJ.1.1 hx⟩, ⟨⟨x, hx⟩, rfl⟩, rfl⟩
      refine ⟨I, ?_, hImap⟩
      simp only [Finset.mem_filter, indepSets, Finset.mem_univ, true_and]
      refine ⟨fun a ha b hb => ?_, (hPQ I).mpr (hImap.symm ▸ hJ.2)⟩
      have haJ : a.1 ∈ J := hImap ▸ Finset.mem_map_of_mem emb ha
      have hbJ : b.1 ∈ J := hImap ▸ Finset.mem_map_of_mem emb hb
      exact hJ.1.2 a.1 haJ b.1 hbJ
    · intro I _
      unfold hcWeight
      rw [Finset.prod_map]
      refine Finset.prod_congr rfl fun x _ => ?_
      simp [lamExt, emb, x.2]
  have hZ : hcZ H lam = subZ F U lamExt := by
    have h := hsum_eq (fun _ => True) (fun _ => True) (fun _ => Iff.rfl)
    simpa [hcZ, subZ] using h
  have hZpos : 0 < hcZ H lam := hcZ_pos H hlam
  have hZne : hcZ H lam ≠ 0 := hZpos.ne'
  have hE_ind : ∀ (P : Finset {x // x ∈ U} → Prop) [DecidablePred P]
      (Q : Finset V → Prop) [DecidablePred Q]
      (hPQ : ∀ I : Finset {x // x ∈ U}, P I ↔ Q (I.map emb)),
      hcE H lam (fun I => if P I then 1 else 0) =
        (∑ J ∈ (indepSub F U).filter Q, ∏ w ∈ J, lamExt w) / hcZ H lam := by
    intro P _ Q _ hPQ
    unfold hcE hcProb
    simp_rw [mul_ite, mul_one, mul_zero]
    have hrew : ∀ I, (if P I then hcWeight lam I / hcZ H lam else 0) =
        (if P I then hcWeight lam I else 0) / hcZ H lam := fun I => by
      split_ifs <;> simp
    simp_rw [hrew]
    rw [← Finset.sum_div, hsum_eq P Q hPQ]
  have hmem_emb : ∀ (x : {u // u ∈ U}) (I : Finset {u // u ∈ U}),
      x ∈ I ↔ x.1 ∈ I.map emb := by
    intro x I
    simp only [Finset.mem_map, emb, Function.Embedding.coeFn_mk]
    exact ⟨fun hx => ⟨x, hx, rfl⟩, fun ⟨y, hy, h⟩ => Subtype.ext h ▸ hy⟩
  have hMarg : hcMarg H lam r = subZIn F U lamExt r.1 / hcZ H lam := by
    unfold hcMarg subZIn
    exact hE_ind (fun I => r ∈ I) (fun J => r.1 ∈ J) (fun I => hmem_emb r I)
  have hOneSubMarg : 1 - hcMarg H lam r = subZOut F U lamExt r.1 / hcZ H lam := by
    rw [hMarg]
    have hadd : hcZ H lam = subZIn F U lamExt r.1 + subZOut F U lamExt r.1 := by
      rw [hZ]; exact subZ_eq_add F U lamExt r.1
    field_simp [hZne]
    linarith
  have hInIn : hcE H lam (fun I => if r ∈ I ∧ u ∈ I then 1 else 0) =
      (∑ J ∈ (indepSub F U).filter (fun J => r.1 ∈ J ∧ u.1 ∈ J), ∏ w ∈ J, lamExt w) / hcZ H lam :=
    hE_ind (fun I => r ∈ I ∧ u ∈ I) (fun J => r.1 ∈ J ∧ u.1 ∈ J)
      (fun I => and_congr (hmem_emb r I) (hmem_emb u I))
  have hOutIn : hcE H lam (fun I => if r ∉ I ∧ u ∈ I then 1 else 0) =
      (∑ J ∈ (indepSub F U).filter (fun J => r.1 ∉ J ∧ u.1 ∈ J), ∏ w ∈ J, lamExt w) / hcZ H lam :=
    hE_ind (fun I => r ∉ I ∧ u ∈ I) (fun J => r.1 ∉ J ∧ u.1 ∈ J)
      (fun I => and_congr (not_congr (hmem_emb r I)) (hmem_emb u I))
  unfold hcInf subInf
  rw [if_neg hru, hInIn, hOutIn, hOneSubMarg, hMarg]
  rw [div_div_div_cancel_right₀ hZne, div_div_div_cancel_right₀ hZne]

end SubsetHardCore

section Iso

variable {U U₁ U₂ : Type*} [Fintype U] [DecidableEq U]
variable [Fintype U₁] [DecidableEq U₁] [Fintype U₂] [DecidableEq U₂]

/-- Image of an independent set under a graph isomorphism is an independent set. -/
lemma map_mem_indepSets_of_iso {H₁ : SimpleGraph U₁} {H₂ : SimpleGraph U₂}
    [DecidableRel H₁.Adj] [DecidableRel H₂.Adj] (e : H₁ ≃g H₂) {I : Finset U₁}
    (hI : I ∈ indepSets H₁) :
    I.map e.toEquiv.toEmbedding ∈ indepSets H₂ := by
  rw [mem_indepSets_iff] at hI ⊢
  intro u hu v hv hadj
  rw [Finset.mem_map] at hu hv
  rcases hu with ⟨u', hu', rfl⟩
  rcases hv with ⟨v', hv', rfl⟩
  exact hI u' hu' v' hv' ((e.map_rel_iff).mp hadj)

/-- Preimage of an independent set under a graph isomorphism is an independent set. -/
lemma map_symm_mem_indepSets_of_iso {H₁ : SimpleGraph U₁} {H₂ : SimpleGraph U₂}
    [DecidableRel H₁.Adj] [DecidableRel H₂.Adj] (e : H₁ ≃g H₂) {J : Finset U₂}
    (hJ : J ∈ indepSets H₂) :
    J.map e.symm.toEquiv.toEmbedding ∈ indepSets H₁ :=
  map_mem_indepSets_of_iso e.symm hJ

omit [Fintype U₁] [DecidableEq U₁] [Fintype U₂] [DecidableEq U₂] in
/-- `hcWeight` is preserved under a graph isomorphism. -/
lemma hcWeight_map_iso {H₁ : SimpleGraph U₁} {H₂ : SimpleGraph U₂}
    (e : H₁ ≃g H₂) (lam₂ : U₂ → ℝ) (I : Finset U₁) :
    hcWeight (fun u => lam₂ (e u)) I = hcWeight lam₂ (I.map e.toEquiv.toEmbedding) := by
  unfold hcWeight
  rw [Finset.prod_map]
  rfl

omit [Fintype U₁] [DecidableEq U₁] [Fintype U₂] [DecidableEq U₂] in
lemma map_symm_map_iso {H₁ : SimpleGraph U₁} {H₂ : SimpleGraph U₂}
    (e : H₁ ≃g H₂) (J : Finset U₂) :
    (J.map e.symm.toEquiv.toEmbedding).map e.toEquiv.toEmbedding = J := by
  have hcomp : e.symm.toEquiv.toEmbedding.trans e.toEquiv.toEmbedding =
      Function.Embedding.refl U₂ := by
    ext x
    exact e.apply_symm_apply x
  rw [Finset.map_map, hcomp, Finset.map_refl]

omit [Fintype U₁] [DecidableEq U₁] [Fintype U₂] [DecidableEq U₂] in
lemma mem_map_iso_iff {H₁ : SimpleGraph U₁} {H₂ : SimpleGraph U₂}
    (e : H₁ ≃g H₂) (I : Finset U₁) (v : U₁) :
    e v ∈ I.map e.toEquiv.toEmbedding ↔ v ∈ I := by
  constructor
  · intro h
    rcases Finset.mem_map.mp h with ⟨u, hu, hEq⟩
    exact (e.injective hEq) ▸ hu
  · intro h
    exact Finset.mem_map.mpr ⟨v, h, rfl⟩

/-- `hcZ` is preserved under a graph isomorphism. -/
lemma hcZ_eq_of_iso {H₁ : SimpleGraph U₁} {H₂ : SimpleGraph U₂}
    [DecidableRel H₁.Adj] [DecidableRel H₂.Adj] (e : H₁ ≃g H₂) (lam₂ : U₂ → ℝ) :
    hcZ H₁ (fun u => lam₂ (e u)) = hcZ H₂ lam₂ := by
  unfold hcZ
  refine Finset.sum_bij (fun I _ => I.map e.toEquiv.toEmbedding) ?_ ?_ ?_ ?_
  · intro I hI; exact map_mem_indepSets_of_iso e hI
  · intro I₁ _ I₂ _ hEq; exact Finset.map_injective e.toEquiv.toEmbedding hEq
  · intro J hJ
    exact ⟨J.map e.symm.toEquiv.toEmbedding, map_symm_mem_indepSets_of_iso e hJ,
      map_symm_map_iso e J⟩
  · intro I _; exact hcWeight_map_iso e lam₂ I

/-- `hcProb` is preserved under a graph isomorphism. -/
lemma hcProb_eq_of_iso {H₁ : SimpleGraph U₁} {H₂ : SimpleGraph U₂}
    [DecidableRel H₁.Adj] [DecidableRel H₂.Adj] (e : H₁ ≃g H₂) (lam₂ : U₂ → ℝ) (I : Finset U₁) :
    hcProb H₁ (fun u => lam₂ (e u)) I = hcProb H₂ lam₂ (I.map e.toEquiv.toEmbedding) := by
  unfold hcProb
  rw [hcWeight_map_iso e lam₂ I, hcZ_eq_of_iso e lam₂]

/-- `hcE` is preserved under a graph isomorphism. -/
lemma hcE_eq_of_iso {H₁ : SimpleGraph U₁} {H₂ : SimpleGraph U₂}
    [DecidableRel H₁.Adj] [DecidableRel H₂.Adj] (e : H₁ ≃g H₂) (lam₂ : U₂ → ℝ)
    (g : Finset U₂ → ℝ) :
    hcE H₁ (fun u => lam₂ (e u)) (fun I => g (I.map e.toEquiv.toEmbedding)) = hcE H₂ lam₂ g := by
  unfold hcE
  refine Finset.sum_bij (fun I _ => I.map e.toEquiv.toEmbedding) ?_ ?_ ?_ ?_
  · intro I hI; exact map_mem_indepSets_of_iso e hI
  · intro I₁ _ I₂ _ hEq; exact Finset.map_injective e.toEquiv.toEmbedding hEq
  · intro J hJ
    exact ⟨J.map e.symm.toEquiv.toEmbedding, map_symm_mem_indepSets_of_iso e hJ,
      map_symm_map_iso e J⟩
  · intro I _; rw [hcProb_eq_of_iso e lam₂ I]

/-- `hcMarg` is preserved under a graph isomorphism. -/
lemma hcMarg_eq_of_iso {H₁ : SimpleGraph U₁} {H₂ : SimpleGraph U₂}
    [DecidableRel H₁.Adj] [DecidableRel H₂.Adj] (e : H₁ ≃g H₂) (lam₂ : U₂ → ℝ) (v : U₁) :
    hcMarg H₁ (fun u => lam₂ (e u)) v = hcMarg H₂ lam₂ (e v) := by
  unfold hcMarg
  rw [← hcE_eq_of_iso e lam₂ (fun J => if e v ∈ J then 1 else 0)]
  refine hcE_congr H₁ _ fun I _ => ?_
  simp only [mem_map_iso_iff]

/-- `hcInf` is preserved under a graph isomorphism. -/
lemma hcInf_eq_of_iso {H₁ : SimpleGraph U₁} {H₂ : SimpleGraph U₂}
    [DecidableRel H₁.Adj] [DecidableRel H₂.Adj] (e : H₁ ≃g H₂) (lam₂ : U₂ → ℝ) (r u : U₁) :
    hcInf H₁ (fun v => lam₂ (e v)) r u = hcInf H₂ lam₂ (e r) (e u) := by
  unfold hcInf
  by_cases hru : r = u
  · subst hru; simp
  · have heru : e r ≠ e u := fun h => hru (e.injective h)
    rw [if_neg hru, if_neg heru, hcMarg_eq_of_iso e lam₂ r]
    have h1 :
        hcE H₁ (fun v => lam₂ (e v)) (fun I => if r ∈ I ∧ u ∈ I then 1 else 0) =
          hcE H₂ lam₂ (fun J => if e r ∈ J ∧ e u ∈ J then 1 else 0) := by
      rw [← hcE_eq_of_iso e lam₂ (fun J => if e r ∈ J ∧ e u ∈ J then 1 else 0)]
      exact hcE_congr H₁ _ fun I _ => by simp only [mem_map_iso_iff]
    have h2 :
        hcE H₁ (fun v => lam₂ (e v)) (fun I => if r ∉ I ∧ u ∈ I then 1 else 0) =
          hcE H₂ lam₂ (fun J => if e r ∉ J ∧ e u ∈ J then 1 else 0) := by
      rw [← hcE_eq_of_iso e lam₂ (fun J => if e r ∉ J ∧ e u ∈ J then 1 else 0)]
      exact hcE_congr H₁ _ fun I _ => by simp only [mem_map_iso_iff]
    rw [h1, h2]


end Iso

end ColoringTriangleFree
