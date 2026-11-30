import ColoringTriangleFree.NumWitness

/-!
# Proposition N in Lean: enclosures of the constants of Section 6

`p_z`, `B_z`, `ℓ_s`, `g_j`, `√g_j`, `ψ(1/b_max) - 1`, the tangent data of `ψ` on `𝒴`, `ε_l`,
`ε_l/(1 - ε_l)`, `ρ²`, the ratios `ρ²(B - δ)/(B' - δ)`, and the tangent table of `ψ`.

Each enclosure is proved by unfolding the checker's definition, reading table entries through
`tab_getD` (never by evaluation), and combining the kernel bounds (`rdDn_le_cast`, `le_rdUp_cast`,
`logLo_le`, `le_logHi`, `expLo_le`, `le_expHi`, `sqrtLo_le`, `le_sqrtHi`) with monotonicity.
The tangent table uses the concavity of `ψ` (`OC.psiFun_tangent`), the monotonicity of `ψ` and
the antitonicity of `ψ'` (`psiDeriv_anti`, from `ψ'(y) = ∫₀¹ u/(1 + u y) du`).

Auxiliary lemmas carry the prefix `nc_` (to avoid name clashes with the other `Num*` modules).
-/

open ColoringTriangleFree

namespace ColoringTriangleFree.Num

/-! ### Auxiliary facts -/

theorem nc_tab_getD_ge {α : Type} (n : ℕ) (f : ℕ → α) (i : ℕ) (d : α) (h : n ≤ i) :
    (tab n f).getD i d = d := by
  unfold tab
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (by simpa using h)]
  rfl

theorem nc_sQ_cast : ((sQ : ℚ) : ℝ) = sG := by unfold sQ sG; push_cast; ring
theorem nc_QQ_cast : ((QQ : ℚ) : ℝ) = QG := by unfold QQ QG sG; push_cast; norm_num
theorem nc_deltaQ_cast : ((deltaQ : ℚ) : ℝ) = deltaG := by unfold deltaQ deltaG; push_cast; ring
theorem nc_e0Q_cast : ((e0Q : ℚ) : ℝ) = e0G := by unfold e0Q e0G; push_cast; ring

theorem nc_sQ_pos : (0 : ℚ) < sQ := by unfold sQ; norm_num
theorem nc_QQ_pos : (0 : ℚ) < QQ := by unfold QQ; norm_num

theorem nc_psiFun_eq {y : ℝ} (hy : 0 < y) : psiFun y = (1 + y) / y * Real.log (1 + y) := by
  rw [psiFun, if_neg hy.ne']; ring

theorem nc_psiDeriv_eq {y : ℝ} (hy : 0 < y) :
    psiDeriv y = (y - Real.log (1 + y)) / (y * y) := by
  rw [psiDeriv, if_neg hy.ne']; ring

theorem nc_psiDeriv_zero : psiDeriv 0 = 1 / 2 := by rw [psiDeriv, if_pos rfl]

theorem nc_lo_le_hi {a : QI} {x : ℝ} (h : a.Mem x) : a.lo ≤ a.hi := by
  have := h.1.trans h.2
  exact_mod_cast this

/-! ### `ψ` and `ψ'` -/

theorem psiI_mem (u : ℚ) (hu : 0 ≤ u) : (psiI u).Mem (psiFun (u : ℝ)) := by
  unfold psiI
  split_ifs with h
  · have h0 : u = 0 := le_antisymm h hu
    subst h0
    simp [QI.Mem, psiFun]
  · have h : 0 < u := not_le.mp h
    have hur : (0 : ℝ) < (u : ℝ) := by exact_mod_cast h
    have hlo := logLo_le (1 + u) (by linarith)
    have hhi := le_logHi (1 + u) (by linarith)
    push_cast at hlo hhi
    have hc : 0 ≤ (1 + (u : ℝ)) / (u : ℝ) := by positivity
    have hpsi := nc_psiFun_eq hur
    refine ⟨?_, ?_⟩
    · show ((max 1 (rdDn QI.P ((1 + u) / u * logLo (1 + u))) : ℚ) : ℝ) ≤ _
      rw [Rat.cast_max, Rat.cast_one]
      refine max_le (OC.psiFun_ge_one hur.le) ?_
      calc ((rdDn QI.P ((1 + u) / u * logLo (1 + u)) : ℚ) : ℝ)
          ≤ (((1 + u) / u * logLo (1 + u) : ℚ) : ℝ) := rdDn_le_cast _ _
        _ = (1 + (u : ℝ)) / (u : ℝ) * ((logLo (1 + u) : ℚ) : ℝ) := by push_cast; ring
        _ ≤ (1 + (u : ℝ)) / (u : ℝ) * Real.log (1 + (u : ℝ)) :=
            mul_le_mul_of_nonneg_left hlo hc
        _ = psiFun (u : ℝ) := hpsi.symm
    · show _ ≤ ((rdUp QI.P ((1 + u) / u * logHi (1 + u)) : ℚ) : ℝ)
      calc psiFun (u : ℝ) = (1 + (u : ℝ)) / (u : ℝ) * Real.log (1 + (u : ℝ)) := hpsi
        _ ≤ (1 + (u : ℝ)) / (u : ℝ) * ((logHi (1 + u) : ℚ) : ℝ) :=
            mul_le_mul_of_nonneg_left hhi hc
        _ = (((1 + u) / u * logHi (1 + u) : ℚ) : ℝ) := by push_cast; ring
        _ ≤ _ := le_rdUp_cast _ _

theorem psiI_lo (u : ℚ) : 1 ≤ (psiI u).lo := by
  unfold psiI
  split_ifs
  · exact le_rfl
  · exact le_max_left _ _

theorem psiDerivI_mem (u : ℚ) (hu : 0 ≤ u) : (psiDerivI u).Mem (psiDeriv (u : ℝ)) := by
  unfold psiDerivI
  split_ifs with h
  · have h0 : u = 0 := le_antisymm h hu
    subst h0
    simp [QI.Mem, psiDeriv]
  · have h : 0 < u := not_le.mp h
    have hur : (0 : ℝ) < (u : ℝ) := by exact_mod_cast h
    have hlo := logLo_le (1 + u) (by linarith)
    have hhi := le_logHi (1 + u) (by linarith)
    push_cast at hlo hhi
    have hd := nc_psiDeriv_eq hur
    have huu : 0 < (u : ℝ) * (u : ℝ) := by positivity
    refine ⟨?_, ?_⟩
    · show ((max 0 (rdDn QI.P ((u - logHi (1 + u)) / (u * u))) : ℚ) : ℝ) ≤ _
      rw [Rat.cast_max, Rat.cast_zero]
      refine max_le (OC.psiDeriv_pos hur.le).le ?_
      calc ((rdDn QI.P ((u - logHi (1 + u)) / (u * u)) : ℚ) : ℝ)
          ≤ (((u - logHi (1 + u)) / (u * u) : ℚ) : ℝ) := rdDn_le_cast _ _
        _ = ((u : ℝ) - ((logHi (1 + u) : ℚ) : ℝ)) / ((u : ℝ) * (u : ℝ)) := by push_cast; ring
        _ ≤ ((u : ℝ) - Real.log (1 + (u : ℝ))) / ((u : ℝ) * (u : ℝ)) := by
            apply div_le_div_of_nonneg_right _ huu.le; linarith
        _ = psiDeriv (u : ℝ) := hd.symm
    · show _ ≤ ((rdUp QI.P ((u - logLo (1 + u)) / (u * u)) : ℚ) : ℝ)
      calc psiDeriv (u : ℝ) = ((u : ℝ) - Real.log (1 + (u : ℝ))) / ((u : ℝ) * (u : ℝ)) := hd
        _ ≤ ((u : ℝ) - ((logLo (1 + u) : ℚ) : ℝ)) / ((u : ℝ) * (u : ℝ)) := by
            apply div_le_div_of_nonneg_right _ huu.le; linarith
        _ = (((u - logLo (1 + u)) / (u * u) : ℚ) : ℝ) := by push_cast; ring
        _ ≤ _ := le_rdUp_cast _ _

theorem psiDerivI_lo (u : ℚ) : 0 ≤ (psiDerivI u).lo := by
  unfold psiDerivI
  split_ifs
  · show (0 : ℚ) ≤ 1 / 2
    norm_num
  · exact le_max_left _ _

/-- `ψ'` is nonincreasing on `[0, ∞)` (concavity of `ψ`). -/
theorem psiDeriv_anti {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) : psiDeriv b ≤ psiDeriv a := by
  have hb : 0 ≤ b := ha.trans hab
  rw [← OC.integral_frac a ha, ← OC.integral_frac b hb]
  refine intervalIntegral.integral_mono_on zero_le_one (OC.contOn_frac b hb).intervalIntegrable
    (OC.contOn_frac a ha).intervalIntegrable ?_
  intro u hu
  have hu0 : 0 ≤ u := hu.1
  have h1 : 0 < 1 + u * a := by have := mul_nonneg hu0 ha; linarith
  have h2 : u * a ≤ u * b := mul_le_mul_of_nonneg_left hab hu0
  exact div_le_div_of_nonneg_left hu0 h1 (by linarith)

/-! ### `p_z` and `B_z` -/

theorem nc_uQ_cast (z : ℕ) : ((uQ z : ℚ) : ℝ) = (bandNat z : ℝ) / 20000 / sG := by
  unfold uQ sG
  rw [Rat.mkRat_eq_div]
  push_cast
  ring

theorem nc_uQ_nonneg (z : ℕ) : 0 ≤ uQ z := by
  unfold uQ
  rw [Rat.mkRat_eq_div]
  positivity

theorem nc_pT_eq (z : ℕ) (hz : z < 113) : pT z = psiI (uQ z) := by
  unfold pT pTab
  exact tab_getD 113 _ z _ hz

theorem nc_pT_lo (z : ℕ) (hz : z < 113) : 1 ≤ (pT z).lo := by
  rw [nc_pT_eq z hz]
  exact psiI_lo _

theorem pT_mem (z : Fin 113) : (pT z).Mem (paperWitness.p z) := by
  rw [nc_pT_eq z z.isLt]
  have h2 : paperWitness.p z = psiFun ((uQ z : ℚ) : ℝ) := by
    unfold Witness.p
    rw [paperWitness_ς, nc_uQ_cast]
  rw [h2]
  exact psiI_mem _ (nc_uQ_nonneg z)

theorem nc_BT_eq (z : ℕ) (hz : z < 113) : BT z = BI z := by
  unfold BT BTab
  exact tab_getD 113 BI z _ hz

theorem nc_BT_ge (z : ℕ) (hz : 113 ≤ z) : BT z = ⟨sQ, 1⟩ := by
  unfold BT BTab
  exact nc_tab_getD_ge 113 BI z _ hz

/-- The interval `BI` from an enclosure of `p`. -/
theorem nc_BI_mem (p : QI) (pr : ℝ) (hp : p.Mem pr) (hplo : 1 ≤ p.lo)
    (hge : sG ≤ QG * Real.exp (-pr / QG)) :
    (QI.mk (max sQ (rdDn QI.P (QQ * expLo (-p.hi / QQ)))) (rdUp QI.P (QQ * expHi (-p.lo / QQ)))).Mem
      (QG * Real.exp (-pr / QG)) := by
  have hQ : (0 : ℝ) < QG := OC.QG_pos
  refine ⟨?_, ?_⟩
  · show ((max sQ (rdDn QI.P (QQ * expLo (-p.hi / QQ))) : ℚ) : ℝ) ≤ _
    rw [Rat.cast_max, nc_sQ_cast]
    refine max_le hge ?_
    calc ((rdDn QI.P (QQ * expLo (-p.hi / QQ)) : ℚ) : ℝ)
        ≤ ((QQ * expLo (-p.hi / QQ) : ℚ) : ℝ) := rdDn_le_cast _ _
      _ = QG * ((expLo (-p.hi / QQ) : ℚ) : ℝ) := by rw [Rat.cast_mul, nc_QQ_cast]
      _ ≤ QG * Real.exp ((-p.hi / QQ : ℚ) : ℝ) := mul_le_mul_of_nonneg_left (expLo_le _) hQ.le
      _ ≤ QG * Real.exp (-pr / QG) := by
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hQ.le
          rw [Rat.cast_div, Rat.cast_neg, nc_QQ_cast]
          exact div_le_div_of_nonneg_right (by linarith [hp.2]) hQ.le
  · have h16 : -p.lo / QQ ≤ 16 := by
      rw [div_le_iff₀ nc_QQ_pos]
      linarith [nc_QQ_pos]
    show _ ≤ ((rdUp QI.P (QQ * expHi (-p.lo / QQ)) : ℚ) : ℝ)
    calc QG * Real.exp (-pr / QG) ≤ QG * Real.exp ((-p.lo / QQ : ℚ) : ℝ) := by
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hQ.le
          rw [Rat.cast_div, Rat.cast_neg, nc_QQ_cast]
          exact div_le_div_of_nonneg_right (by linarith [hp.1]) hQ.le
      _ ≤ QG * ((expHi (-p.lo / QQ) : ℚ) : ℝ) := mul_le_mul_of_nonneg_left (le_expHi _ h16) hQ.le
      _ = ((QQ * expHi (-p.lo / QQ) : ℚ) : ℝ) := by rw [Rat.cast_mul, nc_QQ_cast]
      _ ≤ _ := le_rdUp_cast _ _

theorem BT_mem (z : Fin 113) : (BT z).Mem (paperWitness.B z) := by
  rw [nc_BT_eq z z.isLt]
  exact nc_BI_mem (pT z) (paperWitness.p z) (pT_mem z) (nc_pT_lo z z.isLt)
    (OC.B_ge paperWitness z)

theorem BT_lo (z : ℕ) : sQ ≤ (BT z).lo := by
  rcases lt_or_ge z 113 with hz | hz
  · rw [nc_BT_eq z hz]
    exact le_max_left _ _
  · simp [nc_BT_ge z hz]

theorem nc_BT_lo_pos (z : ℕ) : 0 < (BT z).lo := lt_of_lt_of_le nc_sQ_pos (BT_lo z)

theorem nc_BT_lo_le_hi (z : ℕ) : (BT z).lo ≤ (BT z).hi := by
  rcases lt_or_ge z 113 with hz | hz
  · exact nc_lo_le_hi (BT_mem ⟨z, hz⟩)
  · rw [nc_BT_ge z hz]
    show sQ ≤ 1
    unfold sQ
    norm_num

theorem nc_BT0_mem : (BT 0).Mem (bMax sG) := by
  have h := BT_mem 0
  rw [OC.B_zero] at h
  exact h

/-! ### `ℓ_s`, `ψ(1/b_max) - 1`, `ρ²` -/

theorem nc_mem_div {d : QI} {x : ℝ} {cq : ℚ} {c : ℝ} (hd : d.Mem x) (hc : ((cq : ℚ) : ℝ) = c)
    (hcpos : 0 < c) (P : ℕ) :
    (QI.mk (rdDn P (d.lo / cq)) (rdUp P (d.hi / cq))).Mem (x / c) := by
  refine ⟨?_, ?_⟩
  · calc ((rdDn P (d.lo / cq) : ℚ) : ℝ) ≤ ((d.lo / cq : ℚ) : ℝ) := rdDn_le_cast _ _
      _ = ((d.lo : ℚ) : ℝ) / c := by rw [Rat.cast_div, hc]
      _ ≤ x / c := div_le_div_of_nonneg_right hd.1 hcpos.le
  · calc x / c ≤ ((d.hi : ℚ) : ℝ) / c := div_le_div_of_nonneg_right hd.2 hcpos.le
      _ = ((d.hi / cq : ℚ) : ℝ) := by rw [Rat.cast_div, hc]
      _ ≤ _ := le_rdUp_cast _ _

theorem ell_mem : small.ell.Mem ellS := by
  have hd := psiDerivI_mem (2000 / 311) (by norm_num)
  have hcast : (((2000 / 311 : ℚ)) : ℝ) = 1 / sG := by unfold sG; push_cast; norm_num
  rw [hcast] at hd
  have hsq : ((sQ * QQ : ℚ) : ℝ) = sG * QG := by rw [Rat.cast_mul, nc_sQ_cast, nc_QQ_cast]
  exact nc_mem_div hd hsq (mul_pos OC.sG_pos OC.QG_pos) QI.P

theorem ell_lo : 0 ≤ small.ell.lo := by
  show 0 ≤ rdDn QI.P ((psiDerivI (2000 / 311)).lo / (sQ * QQ))
  exact rdDn_nonneg _ (div_nonneg (psiDerivI_lo _) (mul_pos nc_sQ_pos nc_QQ_pos).le)

theorem nc_lowcross_mem (B : QI) (b : ℝ) (hB : B.Mem b) (hb : 0 < b) (hlo : 0 < B.lo) :
    (QI.mk ((psiI (1 / B.hi)).lo - 1) ((psiI (1 / B.lo)).hi - 1)).Mem (psiFun (1 / b) - 1) := by
  have hlo' : (0 : ℝ) < ((B.lo : ℚ) : ℝ) := by exact_mod_cast hlo
  have hhi' : (0 : ℝ) < ((B.hi : ℚ) : ℝ) := lt_of_lt_of_le hb hB.2
  have hhi : 0 < B.hi := by exact_mod_cast hhi'
  have h1 := (psiI_mem (1 / B.hi) (by positivity)).1
  have h2 := (psiI_mem (1 / B.lo) (by positivity)).2
  rw [Rat.cast_div, Rat.cast_one] at h1 h2
  have hm1 : psiFun (1 / ((B.hi : ℚ) : ℝ)) ≤ psiFun (1 / b) :=
    OC.psiFun_mono (by positivity) (one_div_le_one_div_of_le hb hB.2)
  have hm2 : psiFun (1 / b) ≤ psiFun (1 / ((B.lo : ℚ) : ℝ)) :=
    OC.psiFun_mono (by positivity) (one_div_le_one_div_of_le hlo' hB.1)
  refine ⟨?_, ?_⟩
  · show (((psiI (1 / B.hi)).lo - 1 : ℚ) : ℝ) ≤ _
    rw [Rat.cast_sub, Rat.cast_one]
    linarith
  · show _ ≤ (((psiI (1 / B.lo)).hi - 1 : ℚ) : ℝ)
    rw [Rat.cast_sub, Rat.cast_one]
    linarith

theorem lowcross_mem : small.lowcross.Mem (psiFun (1 / bMax sG) - 1) :=
  nc_lowcross_mem (BT 0) (bMax sG) nc_BT0_mem OC.bMax_pos (nc_BT_lo_pos 0)

theorem nc_expHi_one : Real.exp 1 ≤ ((expHi 1 : ℚ) : ℝ) := by
  have h := le_expHi 1 (by norm_num)
  rwa [Rat.cast_one] at h

theorem nc_expLo_one : ((expLo 1 : ℚ) : ℝ) ≤ Real.exp 1 := by
  have h := expLo_le 1
  rwa [Rat.cast_one] at h

theorem rho2_mem : small.rho2.Mem (rhoG ^ 2) := by
  rw [OC.rhoG_sq]
  have hexp1 := nc_expHi_one
  have hexp2 := nc_expLo_one
  have hlo1 : (1 : ℝ) ≤ ((expLo 1 : ℚ) : ℝ) := by
    exact_mod_cast one_le_expLo (by norm_num : (0 : ℚ) ≤ 1)
  have he : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
  have he0 : (0 : ℝ) ≤ e0G := OC.e0G_pos.le
  refine ⟨?_, ?_⟩
  · show ((rdDn QI.P (e0Q / expHi 1) : ℚ) : ℝ) ≤ e0G / Real.exp 1
    calc ((rdDn QI.P (e0Q / expHi 1) : ℚ) : ℝ) ≤ ((e0Q / expHi 1 : ℚ) : ℝ) := rdDn_le_cast _ _
      _ = e0G / ((expHi 1 : ℚ) : ℝ) := by rw [Rat.cast_div, nc_e0Q_cast]
      _ ≤ e0G / Real.exp 1 := div_le_div_of_nonneg_left he0 he hexp1
  · show e0G / Real.exp 1 ≤ ((rdUp QI.P (e0Q / expLo 1) : ℚ) : ℝ)
    calc e0G / Real.exp 1 ≤ e0G / ((expLo 1 : ℚ) : ℝ) :=
          div_le_div_of_nonneg_left he0 (by linarith) hexp2
      _ = ((e0Q / expLo 1 : ℚ) : ℝ) := by rw [Rat.cast_div, nc_e0Q_cast]
      _ ≤ _ := le_rdUp_cast _ _

theorem nc_rho2_lo_nonneg : 0 ≤ small.rho2.lo := by
  show 0 ≤ rdDn QI.P (e0Q / expHi 1)
  apply rdDn_nonneg
  have h2 : (0 : ℚ) < expHi 1 := by
    have : (0 : ℝ) < ((expHi 1 : ℚ) : ℝ) := lt_of_lt_of_le (Real.exp_pos 1) nc_expHi_one
    exact_mod_cast this
  exact div_nonneg (by unfold e0Q; norm_num) h2.le

/-! ### Tangent data of `ψ` on `𝒴` -/

theorem nc_tangYQ_cast (a : Fin 6) : ((tangYQ a : ℚ) : ℝ) = tangY a := by
  fin_cases a <;> simp [tangYQ, tangY]

theorem nc_tangYQ_nonneg (a : ℕ) : 0 ≤ tangYQ a := by
  unfold tangYQ
  split <;> norm_num

theorem nc_dyT_eq (a : ℕ) (ha : a < 6) : dyT a = dyI a := by
  unfold dyT
  rw [show small.dy = tab 6 dyI from rfl]
  exact tab_getD 6 dyI a _ ha

theorem dyT_mem (a : Fin 6) : (dyT a).Mem (psiDeriv (tangY a)) := by
  rw [nc_dyT_eq a a.isLt, ← nc_tangYQ_cast a]
  exact psiDerivI_mem _ (nc_tangYQ_nonneg a)

theorem dyT_lo (a : ℕ) : 0 ≤ (dyT a).lo := by
  rcases lt_or_ge a 6 with ha | ha
  · rw [nc_dyT_eq a ha]
    exact psiDerivI_lo _
  · have h : dyT a = ⟨0, 1⟩ := by
      unfold dyT
      rw [show small.dy = tab 6 dyI from rfl]
      exact nc_tab_getD_ge 6 dyI a _ ha
    simp [h]

theorem nc_icpt_mem (y : ℚ) (hy : 0 ≤ y) :
    (QI.mk (rdDn QI.P ((psiI y).lo - y * (psiDerivI y).hi))
      (rdUp QI.P ((psiI y).hi - y * (psiDerivI y).lo))).Mem
      (psiFun (y : ℝ) - (y : ℝ) * psiDeriv (y : ℝ)) := by
  have hp := psiI_mem y hy
  have hd := psiDerivI_mem y hy
  have hy' : (0 : ℝ) ≤ (y : ℝ) := by exact_mod_cast hy
  have h1 : (y : ℝ) * psiDeriv (y : ℝ) ≤ (y : ℝ) * (((psiDerivI y).hi : ℚ) : ℝ) :=
    mul_le_mul_of_nonneg_left hd.2 hy'
  have h2 : (y : ℝ) * (((psiDerivI y).lo : ℚ) : ℝ) ≤ (y : ℝ) * psiDeriv (y : ℝ) :=
    mul_le_mul_of_nonneg_left hd.1 hy'
  refine ⟨?_, ?_⟩
  · calc ((rdDn QI.P ((psiI y).lo - y * (psiDerivI y).hi) : ℚ) : ℝ)
        ≤ (((psiI y).lo - y * (psiDerivI y).hi : ℚ) : ℝ) := rdDn_le_cast _ _
      _ = (((psiI y).lo : ℚ) : ℝ) - (y : ℝ) * (((psiDerivI y).hi : ℚ) : ℝ) := by push_cast; ring
      _ ≤ _ := by linarith [hp.1]
  · calc psiFun (y : ℝ) - (y : ℝ) * psiDeriv (y : ℝ)
        ≤ (((psiI y).hi : ℚ) : ℝ) - (y : ℝ) * (((psiDerivI y).lo : ℚ) : ℝ) := by linarith [hp.2]
      _ = (((psiI y).hi - y * (psiDerivI y).lo : ℚ) : ℝ) := by push_cast; ring
      _ ≤ _ := le_rdUp_cast _ _

theorem icptT_mem (a : Fin 6) :
    (icptT a).Mem (psiFun (tangY a) - tangY a * psiDeriv (tangY a)) := by
  have h : icptT a = icptI a := by
    unfold icptT
    rw [show small.icpt = tab 6 icptI from rfl]
    exact tab_getD 6 icptI a _ a.isLt
  rw [h, ← nc_tangYQ_cast a]
  exact nc_icpt_mem (tangYQ a) (nc_tangYQ_nonneg a)

/-! ### `g_j` and `√g_j` -/

theorem nc_gapT_eq (j : ℕ) (hj : j < 112) : gapT j = gapI j := by
  unfold gapT
  rw [show small.gap = tab 112 gapI from rfl]
  exact tab_getD 112 gapI j _ hj

theorem nc_gap_mem (B : QI) (b : ℝ) (hB : B.Mem b) (hlo : 0 < B.lo) (hsb : sG ≤ b) :
    (QI.mk (max 0 (rdDn QI.P (1 / sQ - 1 / B.lo))) (rdUp QI.P (1 / sQ - 1 / B.hi))).Mem
      (1 / sG - 1 / b) := by
  have hlo' : (0 : ℝ) < ((B.lo : ℚ) : ℝ) := by exact_mod_cast hlo
  have hb : 0 < b := lt_of_lt_of_le hlo' hB.1
  have h1 : 1 / b ≤ 1 / ((B.lo : ℚ) : ℝ) := one_div_le_one_div_of_le hlo' hB.1
  have h2 : 1 / ((B.hi : ℚ) : ℝ) ≤ 1 / b := one_div_le_one_div_of_le hb hB.2
  have h3 : 1 / b ≤ 1 / sG := one_div_le_one_div_of_le OC.sG_pos hsb
  refine ⟨?_, ?_⟩
  · show ((max 0 (rdDn QI.P (1 / sQ - 1 / B.lo)) : ℚ) : ℝ) ≤ _
    rw [Rat.cast_max, Rat.cast_zero]
    refine max_le (by linarith) ?_
    calc ((rdDn QI.P (1 / sQ - 1 / B.lo) : ℚ) : ℝ) ≤ ((1 / sQ - 1 / B.lo : ℚ) : ℝ) :=
          rdDn_le_cast _ _
      _ = 1 / sG - 1 / ((B.lo : ℚ) : ℝ) := by rw [Rat.cast_sub, Rat.cast_div, Rat.cast_div,
          Rat.cast_one, nc_sQ_cast]
      _ ≤ _ := by linarith
  · show _ ≤ ((rdUp QI.P (1 / sQ - 1 / B.hi) : ℚ) : ℝ)
    calc 1 / sG - 1 / b ≤ 1 / sG - 1 / ((B.hi : ℚ) : ℝ) := by linarith
      _ = ((1 / sQ - 1 / B.hi : ℚ) : ℝ) := by rw [Rat.cast_sub, Rat.cast_div, Rat.cast_div,
          Rat.cast_one, nc_sQ_cast]
      _ ≤ _ := le_rdUp_cast _ _

theorem gapT_mem (j : Fin 112) : (gapT j).Mem (paperWitness.gap j) := by
  rw [nc_gapT_eq j j.isLt]
  have hB : (BT (j + 1)).Mem (paperWitness.B j.succ) := by
    have h := BT_mem j.succ
    rwa [Fin.val_succ] at h
  exact nc_gap_mem (BT (j + 1)) _ hB (nc_BT_lo_pos _) (OC.B_ge paperWitness j.succ)

theorem gapT_lo (j : ℕ) : 0 ≤ (gapT j).lo := by
  rcases lt_or_ge j 112 with hj | hj
  · rw [nc_gapT_eq j hj]
    exact le_max_left _ _
  · have h : gapT j = ⟨0, 1⟩ := by
      unfold gapT
      rw [show small.gap = tab 112 gapI from rfl]
      exact nc_tab_getD_ge 112 gapI j _ hj
    simp [h]

theorem nc_sgap_mem (g : QI) (x : ℝ) (hg : g.Mem x) :
    (QI.mk (sqrtLo g.lo) (sqrtHi g.hi)).Mem (Real.sqrt x) :=
  ⟨(sqrtLo_le g.lo).trans (Real.sqrt_le_sqrt hg.1),
    (Real.sqrt_le_sqrt hg.2).trans (le_sqrtHi g.hi)⟩

theorem sgapT_mem (j : Fin 112) : (sgapT j).Mem (Real.sqrt (paperWitness.gap j)) := by
  have h : sgapT j = sgapI j := by
    unfold sgapT
    rw [show small.sgap = tab 112 sgapI from rfl]
    exact tab_getD 112 sgapI j _ j.isLt
  rw [h]
  have hg := gapT_mem j
  rw [nc_gapT_eq j j.isLt] at hg
  exact nc_sgap_mem (gapI j) _ hg

/-! ### `ε_l`, `η_l` and `ε_l/(1 - η_l)` -/

theorem nc_eta_mem (E : QI) (e : ℝ) (hE : E.Mem e) (B : QI) (b : ℝ)
    (hB : B.Mem b) (hb : 0 < b) (hlo : 0 < B.lo) :
    (QI.mk (min E.lo (sQ / B.hi)) (min E.hi (sQ / B.lo))).Mem (min e (sG / b)) := by
  have hlo' : (0 : ℝ) < ((B.lo : ℚ) : ℝ) := by exact_mod_cast hlo
  have hs : (0 : ℝ) ≤ sG := OC.sG_pos.le
  refine ⟨?_, ?_⟩
  · show ((min E.lo (sQ / B.hi) : ℚ) : ℝ) ≤ _
    rw [Rat.cast_min, Rat.cast_div, nc_sQ_cast]
    exact min_le_min hE.1 (div_le_div_of_nonneg_left hs hb hB.2)
  · show _ ≤ ((min E.hi (sQ / B.lo) : ℚ) : ℝ)
    rw [Rat.cast_min, Rat.cast_div, nc_sQ_cast]
    exact min_le_min hE.2 (div_le_div_of_nonneg_left hs hlo' hB.1)

theorem nc_slab_coef (l : Fin 720) :
    (0 : ℚ) ≤ 1 - (((l : ℕ) : ℚ) + 1) / 720 ∧
      (((1 - (((l : ℕ) : ℚ) + 1) / 720 : ℚ)) : ℝ) = 1 - ((l : ℝ) + 1) / 720 := by
  have hl : ((l : ℕ) : ℚ) + 1 ≤ 720 := by
    have : (l : ℕ) + 1 ≤ 720 := l.isLt
    exact_mod_cast this
  refine ⟨?_, ?_⟩
  · rw [sub_nonneg, div_le_one (by norm_num)]
    exact hl
  · push_cast
    ring

theorem epsI_mem (l : Fin 720) : (epsI l).Mem (epsSlab l) := by
  obtain ⟨hc, hcast⟩ := nc_slab_coef l
  have hc' : (0 : ℝ) ≤ (((1 - (((l : ℕ) : ℚ) + 1) / 720 : ℚ)) : ℝ) := by exact_mod_cast hc
  have hE := ell_mem
  unfold epsSlab
  refine ⟨?_, ?_⟩
  · show (((1 - (((l : ℕ) : ℚ) + 1) / 720) * small.ell.lo : ℚ) : ℝ) ≤ _
    rw [Rat.cast_mul, hcast]
    rw [hcast] at hc'
    exact mul_le_mul_of_nonneg_left hE.1 hc'
  · show _ ≤ (((1 - (((l : ℕ) : ℚ) + 1) / 720) * small.ell.hi : ℚ) : ℝ)
    rw [Rat.cast_mul, hcast]
    rw [hcast] at hc'
    exact mul_le_mul_of_nonneg_left hE.2 hc'

theorem epsI_lo_nonneg (l : Fin 720) : 0 ≤ (epsI l).lo := by
  show 0 ≤ (1 - (((l : ℕ) : ℚ) + 1) / 720) * small.ell.lo
  exact mul_nonneg (nc_slab_coef l).1 ell_lo

theorem etaI_mem (l : Fin 720) : (etaI l).Mem (min (epsSlab l) (sG / bMax sG)) :=
  nc_eta_mem (epsI l) (epsSlab l) (epsI_mem l) (BT 0) (bMax sG) nc_BT0_mem OC.bMax_pos
    (nc_BT_lo_pos 0)

theorem epsSlab_nonneg (l : Fin 720) : 0 ≤ epsSlab l := by
  unfold epsSlab
  have hl : ((l : ℕ) : ℝ) + 1 ≤ 720 := by
    have : (l : ℕ) + 1 ≤ 720 := l.isLt
    exact_mod_cast this
  refine mul_nonneg ?_ OC.ellS_pos.le
  rw [sub_nonneg, div_le_one (by norm_num)]
  exact hl

theorem nc_fb_mem (e η : QI) (x y : ℝ) (he : e.Mem x) (hη : η.Mem y) (h : η.hi < 1)
    (he0 : 0 ≤ e.lo) :
    (QI.mk (rdDn QI.P (e.lo / (1 - η.lo))) (rdUp QI.P (e.hi / (1 - η.hi)))).Mem
      (x / (1 - y)) := by
  have h' : ((η.hi : ℚ) : ℝ) < 1 := by exact_mod_cast h
  have he0' : (0 : ℝ) ≤ ((e.lo : ℚ) : ℝ) := by exact_mod_cast he0
  have hx0 : 0 ≤ x := he0'.trans he.1
  have hy1 : y < 1 := lt_of_le_of_lt hη.2 h'
  have h1y : 0 < 1 - y := by linarith
  have h1h : 0 < 1 - ((η.hi : ℚ) : ℝ) := by linarith
  refine ⟨?_, ?_⟩
  · calc ((rdDn QI.P (e.lo / (1 - η.lo)) : ℚ) : ℝ) ≤ ((e.lo / (1 - η.lo) : ℚ) : ℝ) :=
          rdDn_le_cast _ _
      _ = ((e.lo : ℚ) : ℝ) / (1 - ((η.lo : ℚ) : ℝ)) := by
          rw [Rat.cast_div, Rat.cast_sub, Rat.cast_one]
      _ ≤ ((e.lo : ℚ) : ℝ) / (1 - y) :=
          div_le_div_of_nonneg_left he0' h1y (by linarith [hη.1])
      _ ≤ x / (1 - y) := div_le_div_of_nonneg_right he.1 h1y.le
  · calc x / (1 - y) ≤ x / (1 - ((η.hi : ℚ) : ℝ)) :=
          div_le_div_of_nonneg_left hx0 h1h (by linarith [hη.2])
      _ ≤ ((e.hi : ℚ) : ℝ) / (1 - ((η.hi : ℚ) : ℝ)) := div_le_div_of_nonneg_right he.2 h1h.le
      _ = ((e.hi / (1 - η.hi) : ℚ) : ℝ) := by rw [Rat.cast_div, Rat.cast_sub, Rat.cast_one]
      _ ≤ _ := le_rdUp_cast _ _

theorem fbI_mem (l : Fin 720) (h : (etaI l).hi < 1) :
    (fbI l).Mem (epsSlab l / (1 - min (epsSlab l) (sG / bMax sG))) :=
  nc_fb_mem (epsI l) (etaI l) (epsSlab l) _ (epsI_mem l) (etaI_mem l) h (epsI_lo_nonneg l)

/-! ### The ratios `ρ²(B - δ)/(B' - δ)` -/

theorem nc_ratio_le {a b c A B C : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (haA : a ≤ A) (hbB : b ≤ B)
    (hC : 0 < C) (hCc : C ≤ c) : a * b / c ≤ A * B / C := by
  have hA : 0 ≤ A := ha.trans haA
  have h1 : a * b ≤ A * B := mul_le_mul haA hbB hb hA
  have h2 : a * b / c ≤ a * b / C := div_le_div_of_nonneg_left (mul_nonneg ha hb) hC hCc
  have h3 : a * b / C ≤ A * B / C := div_le_div_of_nonneg_right h1 hC.le
  linarith

theorem nc_delta_lt_s : deltaG < sG := by unfold deltaG sG; norm_num

theorem ratioLo_le (z j : Fin 112) :
    ((ratioLo z j : ℚ) : ℝ) ≤
      rhoG ^ 2 * (paperWitness.B z.succ - deltaG) / (paperWitness.B j.castSucc - deltaG) := by
  have hr := rho2_mem
  have hr0 : (0 : ℝ) ≤ ((small.rho2.lo : ℚ) : ℝ) := by exact_mod_cast nc_rho2_lo_nonneg
  have hBz : (BT (z + 1)).Mem (paperWitness.B z.succ) := by
    have h := BT_mem z.succ
    rwa [Fin.val_succ] at h
  have hBj : (BT j).Mem (paperWitness.B j.castSucc) := by
    have h := BT_mem j.castSucc
    rwa [Fin.val_castSucc] at h
  have hlo : sG ≤ (((BT (z + 1)).lo : ℚ) : ℝ) := by
    rw [← nc_sQ_cast]
    exact_mod_cast BT_lo (z + 1)
  have hsd := nc_delta_lt_s
  have hBj0 : sG ≤ paperWitness.B j.castSucc := OC.B_ge paperWitness _
  unfold ratioLo
  calc ((rdDn QI.P (small.rho2.lo * ((BT (z + 1)).lo - deltaQ) / ((BT j).hi - deltaQ)) : ℚ) : ℝ)
      ≤ ((small.rho2.lo * ((BT (z + 1)).lo - deltaQ) / ((BT j).hi - deltaQ) : ℚ) : ℝ) :=
        rdDn_le_cast _ _
    _ = ((small.rho2.lo : ℚ) : ℝ) * ((((BT (z + 1)).lo : ℚ) : ℝ) - deltaG) /
          ((((BT j).hi : ℚ) : ℝ) - deltaG) := by
        rw [Rat.cast_div, Rat.cast_mul, Rat.cast_sub, Rat.cast_sub, nc_deltaQ_cast]
    _ ≤ _ := nc_ratio_le hr0 (by linarith) hr.1 (by linarith [hBz.1]) (by linarith)
          (by linarith [hBj.2])

theorem ratioLo_nonneg (z j : ℕ) : 0 ≤ ratioLo z j := by
  unfold ratioLo
  apply rdDn_nonneg
  have hd : deltaQ = 1 / 100000000 := rfl
  have hs : sQ = 311 / 2000 := rfl
  have h1 : 0 ≤ (BT (z + 1)).lo - deltaQ := by
    have := BT_lo (z + 1)
    rw [hs] at this
    rw [hd]
    linarith
  have h2 : 0 < (BT j).hi - deltaQ := by
    have := BT_lo j
    have := nc_BT_lo_le_hi j
    rw [hs] at *
    rw [hd]
    linarith
  exact div_nonneg (mul_nonneg nc_rho2_lo_nonneg h1) h2.le

theorem le_ratioHi (z j : Fin 112) :
    rhoG ^ 2 * (paperWitness.B z.castSucc - deltaG) / (paperWitness.B j.succ - deltaG) ≤
      ((ratioHi z j : ℚ) : ℝ) := by
  have hr := rho2_mem
  have hBz : (BT z).Mem (paperWitness.B z.castSucc) := by
    have h := BT_mem z.castSucc
    rwa [Fin.val_castSucc] at h
  have hBj : (BT (j + 1)).Mem (paperWitness.B j.succ) := by
    have h := BT_mem j.succ
    rwa [Fin.val_succ] at h
  have hlo : sG ≤ (((BT (j + 1)).lo : ℚ) : ℝ) := by
    rw [← nc_sQ_cast]
    exact_mod_cast BT_lo (j + 1)
  have hsd := nc_delta_lt_s
  have hBz0 : sG ≤ paperWitness.B z.castSucc := OC.B_ge paperWitness _
  have hrho : 0 ≤ rhoG ^ 2 := sq_nonneg _
  unfold ratioHi
  calc rhoG ^ 2 * (paperWitness.B z.castSucc - deltaG) / (paperWitness.B j.succ - deltaG)
      ≤ ((small.rho2.hi : ℚ) : ℝ) * ((((BT z).hi : ℚ) : ℝ) - deltaG) /
          ((((BT (j + 1)).lo : ℚ) : ℝ) - deltaG) :=
        nc_ratio_le hrho (by linarith) hr.2 (by linarith [hBz.2]) (by linarith)
          (by linarith [hBj.1])
    _ = ((small.rho2.hi * ((BT z).hi - deltaQ) / ((BT (j + 1)).lo - deltaQ) : ℚ) : ℝ) := by
        rw [Rat.cast_div, Rat.cast_mul, Rat.cast_sub, Rat.cast_sub, nc_deltaQ_cast]
    _ ≤ _ := le_rdUp_cast _ _


/-! ### The tangent table of `ψ` -/

theorem psiHat_cast (e : ℚ × ℚ × ℚ) (us u : ℚ) :
    ((psiHat e us u : ℚ) : ℝ) = psiHatR e (us : ℝ) (u : ℝ) := by
  simp only [psiHat, psiHatR, Rat.cast_add, Rat.cast_max, Rat.cast_mul, Rat.cast_sub]

/-- The table entry `psiT jj i` is `psiEntry jj i`. -/
theorem nc_psiT_eq (jj : ℕ) (hjj : jj < 113) (i : ℕ) (hi : i ≤ NBINS) :
    psiT jj i = psiEntry jj i := by
  have hN : NBINS = 1024 := rfl
  have hlt : jj * (NBINS + 1) + i < 113 * (NBINS + 1) := by rw [hN] at hi ⊢; omega
  have hdiv : (jj * (NBINS + 1) + i) / (NBINS + 1) = jj := by rw [hN] at hi ⊢; omega
  have hmod : (jj * (NBINS + 1) + i) % (NBINS + 1) = i := by rw [hN] at hi ⊢; omega
  unfold psiT psiTab
  rw [tab_getD _ _ _ _ hlt, hdiv, hmod]

/-- The tangent of `u ↦ ψ(u/b)` at `u*` lies below the convex bound `psiHatR`. -/
theorem nc_psiHatR_ge {e : ℚ × ℚ × ℚ} {us g v u : ℝ} (hv : v ≤ (e.1 : ℝ))
    (hgl : (e.2.1 : ℝ) ≤ g) (hgh : g ≤ (e.2.2 : ℝ)) : v + g * (u - us) ≤ psiHatR e us u := by
  unfold psiHatR
  rcases le_total 0 (u - us) with h | h
  · have h1 : g * (u - us) ≤ (e.2.2 : ℝ) * (u - us) := mul_le_mul_of_nonneg_right hgh h
    have h2 := le_max_left ((e.2.2 : ℝ) * (u - us)) ((e.2.1 : ℝ) * (u - us))
    linarith
  · have h1 : g * (u - us) ≤ (e.2.1 : ℝ) * (u - us) := mul_le_mul_of_nonpos_right hgl h
    have h2 := le_max_right ((e.2.2 : ℝ) * (u - us)) ((e.2.1 : ℝ) * (u - us))
    linarith

/-- The entry at `i = 0`: the slope `ψ'(0)/b = 1/(2b)` is at most `rdUp (1/(2 B.lo))`. -/
theorem nc_entry_zero (Bq : QI) (b : ℝ) (hB : Bq.Mem b) (hlo : 0 < Bq.lo) :
    psiDeriv 0 / b ≤ ((rdUp PL (1 / (2 * Bq.lo)) : ℚ) : ℝ) := by
  have hlo' : (0 : ℝ) < ((Bq.lo : ℚ) : ℝ) := by exact_mod_cast hlo
  rw [nc_psiDeriv_zero]
  calc (1 / 2) / b ≤ (1 / 2) / ((Bq.lo : ℚ) : ℝ) :=
        div_le_div_of_nonneg_left (by norm_num) hlo' hB.1
    _ = ((1 / (2 * Bq.lo) : ℚ) : ℝ) := by
        rw [Rat.cast_div, Rat.cast_mul, Rat.cast_one, Rat.cast_ofNat]
        ring
    _ ≤ _ := le_rdUp_cast _ _

/-- The entry at `i > 0`, written with `us = u*` and `Bq = BT jj`. -/
theorem nc_entry_pos (Bq : QI) (b : ℝ) (hB : Bq.Mem b) (hlo : 0 < Bq.lo) (us : ℚ)
    (hus : 0 < us) :
    psiFun ((us : ℝ) / b) ≤
        ((rdUp PL ((1 + us / Bq.lo) / (us / Bq.lo) * logHi (1 + us / Bq.lo)) : ℚ) : ℝ) ∧
    ((max 0 (rdDn PL ((us / Bq.lo - logHi (1 + us / Bq.lo)) / (us / Bq.lo * (us / Bq.lo)) /
        Bq.hi)) : ℚ) : ℝ) ≤ psiDeriv ((us : ℝ) / b) / b ∧
    psiDeriv ((us : ℝ) / b) / b ≤
      ((rdUp PL ((us / Bq.hi - logLo (1 + us / Bq.hi)) / (us / Bq.hi * (us / Bq.hi)) /
        Bq.lo) : ℚ) : ℝ) := by
  have hlo' : (0 : ℝ) < ((Bq.lo : ℚ) : ℝ) := by exact_mod_cast hlo
  have hb : 0 < b := lt_of_lt_of_le hlo' hB.1
  have hhi' : (0 : ℝ) < ((Bq.hi : ℚ) : ℝ) := lt_of_lt_of_le hb hB.2
  have hhi : 0 < Bq.hi := by exact_mod_cast hhi'
  have hus' : (0 : ℝ) < (us : ℝ) := by exact_mod_cast hus
  have hY : 0 < (us : ℝ) / b := div_pos hus' hb
  have hyh : 0 < (us : ℝ) / ((Bq.lo : ℚ) : ℝ) := div_pos hus' hlo'
  have hyl : 0 < (us : ℝ) / ((Bq.hi : ℚ) : ℝ) := div_pos hus' hhi'
  have hYh : (us : ℝ) / b ≤ (us : ℝ) / ((Bq.lo : ℚ) : ℝ) :=
    div_le_div_of_nonneg_left hus'.le hlo' hB.1
  have hlY : (us : ℝ) / ((Bq.hi : ℚ) : ℝ) ≤ (us : ℝ) / b :=
    div_le_div_of_nonneg_left hus'.le hb hB.2
  have hd0 : 0 ≤ psiDeriv ((us : ℝ) / b) := (OC.psiDeriv_pos hY.le).le
  have hLh := le_logHi (1 + us / Bq.lo) (by have := div_pos hus hlo; linarith)
  have hLl := logLo_le (1 + us / Bq.hi) (by have := div_pos hus hhi; linarith)
  rw [Rat.cast_add, Rat.cast_one, Rat.cast_div] at hLh hLl
  refine ⟨?_, ?_, ?_⟩
  · calc psiFun ((us : ℝ) / b) ≤ psiFun ((us : ℝ) / ((Bq.lo : ℚ) : ℝ)) :=
          OC.psiFun_mono hY.le hYh
      _ = (1 + (us : ℝ) / ((Bq.lo : ℚ) : ℝ)) / ((us : ℝ) / ((Bq.lo : ℚ) : ℝ)) *
            Real.log (1 + (us : ℝ) / ((Bq.lo : ℚ) : ℝ)) := nc_psiFun_eq hyh
      _ ≤ (1 + (us : ℝ) / ((Bq.lo : ℚ) : ℝ)) / ((us : ℝ) / ((Bq.lo : ℚ) : ℝ)) *
            ((logHi (1 + us / Bq.lo) : ℚ) : ℝ) :=
          mul_le_mul_of_nonneg_left hLh (by positivity)
      _ = (((1 + us / Bq.lo) / (us / Bq.lo) * logHi (1 + us / Bq.lo) : ℚ) : ℝ) := by
          rw [Rat.cast_mul, Rat.cast_div, Rat.cast_add, Rat.cast_one, Rat.cast_div]
      _ ≤ _ := le_rdUp_cast _ _
  · rw [Rat.cast_max, Rat.cast_zero]
    refine max_le (div_nonneg hd0 hb.le) ?_
    calc ((rdDn PL ((us / Bq.lo - logHi (1 + us / Bq.lo)) / (us / Bq.lo * (us / Bq.lo)) /
          Bq.hi) : ℚ) : ℝ)
        ≤ (((us / Bq.lo - logHi (1 + us / Bq.lo)) / (us / Bq.lo * (us / Bq.lo)) / Bq.hi : ℚ) :
            ℝ) := rdDn_le_cast _ _
      _ = ((us : ℝ) / ((Bq.lo : ℚ) : ℝ) - ((logHi (1 + us / Bq.lo) : ℚ) : ℝ)) /
            ((us : ℝ) / ((Bq.lo : ℚ) : ℝ) * ((us : ℝ) / ((Bq.lo : ℚ) : ℝ))) /
            ((Bq.hi : ℚ) : ℝ) := by
          rw [Rat.cast_div, Rat.cast_div, Rat.cast_sub, Rat.cast_mul, Rat.cast_div]
      _ ≤ ((us : ℝ) / ((Bq.lo : ℚ) : ℝ) - Real.log (1 + (us : ℝ) / ((Bq.lo : ℚ) : ℝ))) /
            ((us : ℝ) / ((Bq.lo : ℚ) : ℝ) * ((us : ℝ) / ((Bq.lo : ℚ) : ℝ))) /
            ((Bq.hi : ℚ) : ℝ) := by
          apply div_le_div_of_nonneg_right _ hhi'.le
          apply div_le_div_of_nonneg_right _ (by positivity)
          linarith
      _ = psiDeriv ((us : ℝ) / ((Bq.lo : ℚ) : ℝ)) / ((Bq.hi : ℚ) : ℝ) := by
          rw [nc_psiDeriv_eq hyh]
      _ ≤ psiDeriv ((us : ℝ) / b) / ((Bq.hi : ℚ) : ℝ) :=
          div_le_div_of_nonneg_right (psiDeriv_anti hY.le hYh) hhi'.le
      _ ≤ psiDeriv ((us : ℝ) / b) / b := div_le_div_of_nonneg_left hd0 hb hB.2
  · calc psiDeriv ((us : ℝ) / b) / b ≤ psiDeriv ((us : ℝ) / b) / ((Bq.lo : ℚ) : ℝ) :=
          div_le_div_of_nonneg_left hd0 hlo' hB.1
      _ ≤ psiDeriv ((us : ℝ) / ((Bq.hi : ℚ) : ℝ)) / ((Bq.lo : ℚ) : ℝ) :=
          div_le_div_of_nonneg_right (psiDeriv_anti hyl.le hlY) hlo'.le
      _ = ((us : ℝ) / ((Bq.hi : ℚ) : ℝ) - Real.log (1 + (us : ℝ) / ((Bq.hi : ℚ) : ℝ))) /
            ((us : ℝ) / ((Bq.hi : ℚ) : ℝ) * ((us : ℝ) / ((Bq.hi : ℚ) : ℝ))) /
            ((Bq.lo : ℚ) : ℝ) := by
          rw [nc_psiDeriv_eq hyl]
      _ ≤ ((us : ℝ) / ((Bq.hi : ℚ) : ℝ) - ((logLo (1 + us / Bq.hi) : ℚ) : ℝ)) /
            ((us : ℝ) / ((Bq.hi : ℚ) : ℝ) * ((us : ℝ) / ((Bq.hi : ℚ) : ℝ))) /
            ((Bq.lo : ℚ) : ℝ) := by
          apply div_le_div_of_nonneg_right _ hlo'.le
          apply div_le_div_of_nonneg_right _ (by positivity)
          linarith
      _ = (((us / Bq.hi - logLo (1 + us / Bq.hi)) / (us / Bq.hi * (us / Bq.hi)) / Bq.lo : ℚ) :
            ℝ) := by
          rw [Rat.cast_div, Rat.cast_div, Rat.cast_sub, Rat.cast_mul, Rat.cast_div]
      _ ≤ _ := le_rdUp_cast _ _

theorem nc_mkRat_cast (i : ℕ) : ((mkRat (i : ℤ) NBINS : ℚ) : ℝ) = (i : ℝ) / (NBINS : ℝ) := by
  rw [Rat.mkRat_eq_div, Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast, Int.cast_natCast]

/-- The bounds of the table entry `psiT jj i` at `u* = i/NBINS`. -/
theorem nc_psiT_bounds (jj : Fin 113) (i : ℕ) (hi : i ≤ NBINS) :
    psiFun ((i : ℝ) / (NBINS : ℝ) / paperWitness.B jj) ≤ ((psiT jj i).1 : ℝ) ∧
    ((psiT jj i).2.1 : ℝ) ≤
      psiDeriv ((i : ℝ) / (NBINS : ℝ) / paperWitness.B jj) / paperWitness.B jj ∧
    psiDeriv ((i : ℝ) / (NBINS : ℝ) / paperWitness.B jj) / paperWitness.B jj ≤
      ((psiT jj i).2.2 : ℝ) ∧
    0 ≤ (psiT jj i).2.1 := by
  rw [nc_psiT_eq jj jj.isLt i hi]
  have hB := BT_mem jj
  have hlo := nc_BT_lo_pos jj
  rcases Nat.eq_zero_or_pos i with h0 | hpos
  · subst h0
    have e0 : ((0 : ℕ) : ℝ) / (NBINS : ℝ) / paperWitness.B jj = 0 := by simp
    rw [e0, psiEntry, if_pos rfl]
    refine ⟨?_, ?_, nc_entry_zero (BT jj) _ hB hlo, le_rfl⟩
    · show psiFun 0 ≤ ((1 : ℚ) : ℝ)
      rw [OC.psiFun_zero, Rat.cast_one]
    · show ((0 : ℚ) : ℝ) ≤ psiDeriv 0 / paperWitness.B jj
      rw [Rat.cast_zero]
      exact div_nonneg (OC.psiDeriv_pos le_rfl).le (OC.B_pos paperWitness jj).le
  · have hi0 : i ≠ 0 := hpos.ne'
    have hus : (0 : ℚ) < mkRat (i : ℤ) NBINS := by
      rw [Rat.mkRat_eq_div]
      have : (0 : ℚ) < (i : ℚ) := by exact_mod_cast hpos
      have hN : (0 : ℚ) < ((NBINS : ℕ) : ℚ) := by norm_num [NBINS]
      push_cast
      positivity
    obtain ⟨h1, h2, h3⟩ := nc_entry_pos (BT jj) _ hB hlo (mkRat (i : ℤ) NBINS) hus
    rw [nc_mkRat_cast] at h1 h2 h3
    rw [psiEntry, if_neg hi0]
    exact ⟨h1, h2, h3, le_max_left _ _⟩

theorem psiT_slopes (jj : Fin 113) (i : ℕ) (hi : i ≤ NBINS) :
    0 ≤ (psiT jj i).2.1 ∧ 0 ≤ (psiT jj i).2.2 := by
  obtain ⟨-, -, h3, h4⟩ := nc_psiT_bounds jj i hi
  refine ⟨h4, ?_⟩
  have hb : 0 < paperWitness.B jj := OC.B_pos paperWitness jj
  have hy : 0 ≤ (i : ℝ) / (NBINS : ℝ) / paperWitness.B jj :=
    div_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) hb.le
  have h5 : (0 : ℝ) ≤ ((psiT jj i).2.2 : ℝ) :=
    le_trans (div_nonneg (OC.psiDeriv_pos hy).le hb.le) h3
  exact_mod_cast h5

/-- The tangent bound: `ψ(u/B_{jj}) ≤ v + max{gh (u - u*), gl (u - u*)}` for every `u ≥ 0`,
where `(v, gl, gh)` is the table entry at `u* = i/NBINS`. -/
theorem psiT_sound (jj : Fin 113) (i : ℕ) (hi : i ≤ NBINS) {u : ℝ} (hu : 0 ≤ u) :
    psiFun (u / paperWitness.B jj) ≤ psiHatR (psiT jj i) ((i : ℝ) / (NBINS : ℝ)) u := by
  obtain ⟨h1, h2, h3, -⟩ := nc_psiT_bounds jj i hi
  have hb : 0 < paperWitness.B jj := OC.B_pos paperWitness jj
  have hus : 0 ≤ (i : ℝ) / (NBINS : ℝ) := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have ht := OC.psiFun_tangent (div_nonneg hu hb.le) (div_nonneg hus hb.le)
  have e : psiDeriv ((i : ℝ) / (NBINS : ℝ) / paperWitness.B jj) *
      (u / paperWitness.B jj - (i : ℝ) / (NBINS : ℝ) / paperWitness.B jj) =
      psiDeriv ((i : ℝ) / (NBINS : ℝ) / paperWitness.B jj) / paperWitness.B jj *
        (u - (i : ℝ) / (NBINS : ℝ)) := by ring
  rw [e] at ht
  exact ht.trans (nc_psiHatR_ge h1 h2 h3)

end ColoringTriangleFree.Num
