import ColoringTriangleFree.NumRows
import ColoringTriangleFree.NumEnvelope
import ColoringTriangleFree.NumIntegral
import ColoringTriangleFree.NumBox

/-!
# Proposition N in Lean: soundness of the checker

* `cornerOK_of_test`: a corner test of the checker implies the real condition `cornerOK`;
* `boxOK_sound`: an accepted box implies the inequality of Proposition N at its feasible points;
* `cover_sound`, `cellOK_sound`: the adaptive cover;
* `slabOK_sound`: `slabOK l = true` implies the inequality of Proposition N on the slab `I_l`,
  for all pairs of types;
* `propN_of_slabOK`, `propN_of_slabsOK`: Proposition N for the witness of the paper from the
  Boolean facts `slabOK l = true`.

No `native_decide` is used in this module: the Boolean facts are hypotheses here; they are
established in the modules `NumRun*.lean`, and combined in `NumFinal.lean`.
-/

open ColoringTriangleFree

namespace ColoringTriangleFree.Num

/-- The inequality of Proposition N at one point `(x, t, t̄)`, for the slab `l` and types `z, j`. -/
def GoodPt (l : Fin 720) (z j : Fin 112) (x t tb : ℝ) : Prop :=
  x * (∫ u in (0 : ℝ)..1, paperWitness.Jfun l z j (1 - tb - u * t)) + 2 / 10000000 ≤
    (1 - (720 * x - (l : ℝ))) * paperWitness.Lrow l z j l.castSucc x t tb +
      (720 * x - (l : ℝ)) * paperWitness.Lrow l z j l.succ x t tb

/-! ### Casts of the row pieces and of a corner test -/

theorem planeVal_cast (p : Plane) (x pht : ℚ) :
    ((planeVal p x pht : ℚ) : ℝ) = planeValR p (x : ℝ) (pht : ℝ) := by
  simp only [planeVal, planeValR]; push_cast; rfl

theorem rowA_cast (R : RowC) (x : ℚ) : ((rowA R x : ℚ) : ℝ) = rowAR R (x : ℝ) := by
  simp only [rowA, rowAR]; push_cast; ring

theorem rowP_cast (R : RowC) (x pht : ℚ) :
    ((rowP R x pht : ℚ) : ℝ) = rowPR R (x : ℝ) (pht : ℝ) := by
  simp only [rowP, rowPR]; push_cast; simp only [planeVal_cast]

theorem marginQ_cast : ((marginQ : ℚ) : ℝ) = 2 / 10000000 := by
  simp only [marginQ]; push_cast; ring

/-- The real value of a relaxed row at a corner `(ta, cb)` and an endpoint `x`. -/
noncomputable def cornerRow (R : RowC) (ed et : ℚ × ℚ × ℚ) (ds ts ta cb x : ℝ) : ℝ :=
  rowValR R x cb (psiHatR ed ds (cb + ta * x)) (psiHatR et ts (ta * x))

theorem cornerOK_of_ineqs (R0 R1 : RowC) (ed et : ℚ × ℚ × ℚ) (ds ts g lr x0 x1 ta cb Kb : ℝ)
    (h1 : x0 * g + Kb / ta + 2 / 10000000 ≤
      (1 - (x0 * 720 - lr)) * cornerRow R0 ed et ds ts ta cb x0 +
        (x0 * 720 - lr) * cornerRow R1 ed et ds ts ta cb x0)
    (h2 : (x0 + x1) * g + 2 * (Kb / ta) + 2 * (2 / 10000000) ≤
      (1 - (x0 * 720 - lr)) * cornerRow R0 ed et ds ts ta cb x1 +
        (x0 * 720 - lr) * cornerRow R1 ed et ds ts ta cb x1 +
        (1 - (x1 * 720 - lr)) * cornerRow R0 ed et ds ts ta cb x0 +
        (x1 * 720 - lr) * cornerRow R1 ed et ds ts ta cb x0)
    (h3 : x1 * g + Kb / ta + 2 / 10000000 ≤
      (1 - (x1 * 720 - lr)) * cornerRow R0 ed et ds ts ta cb x1 +
        (x1 * 720 - lr) * cornerRow R1 ed et ds ts ta cb x1) :
    cornerOK R0 R1 ed et ds ts g lr x0 x1 ta cb Kb := by
  unfold cornerOK cornerVal
  simp only [cornerRow] at h1 h2 h3
  refine ⟨?_, ?_, ?_⟩ <;> nlinarith

/-- A corner test of the checker implies the real condition `cornerOK` at that corner. -/
theorem cornerOK_of_test (D : CellData) (ed et : ℚ × ℚ × ℚ) (ds ts x0 x1 ta cb g KA : ℚ) (Kb : ℝ)
    (hKA : ((KA : ℚ) : ℝ) = Kb / (ta : ℝ))
    (h : cornerTest (bern D ed et ds ts x0 x1 (x0 * 720 - (D.l : ℚ)) (x1 * 720 - (D.l : ℚ))
      (rowA D.R0 x0) (rowA D.R0 x1) (rowA D.R1 x0) (rowA D.R1 x1) ta cb) x0 x1 g KA = true) :
    cornerOK D.R0 D.R1 ed et (ds : ℝ) (ts : ℝ) (g : ℝ) (D.l : ℝ) (x0 : ℝ) (x1 : ℝ) (ta : ℝ)
      (cb : ℝ) Kb := by
  simp only [cornerTest, bern, Bool.and_eq_true] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  have c1 := (Rat.cast_le (K := ℝ)).mpr (of_decide_eq_true h1)
  have c2 := (Rat.cast_le (K := ℝ)).mpr (of_decide_eq_true h2)
  have c3 := (Rat.cast_le (K := ℝ)).mpr (of_decide_eq_true h3)
  push_cast [rowA_cast, rowP_cast, psiHat_cast, marginQ_cast, hKA] at c1 c2 c3
  apply cornerOK_of_ineqs
  · simp only [cornerRow, rowValR]; linarith
  · simp only [cornerRow, rowValR]; linarith
  · simp only [cornerRow, rowValR]; linarith

/-! ### Unpacking `boxOK` -/

/-- The Bernstein triple of the checker at a corner `(ta, cb)` of the box `[x0, x1] × …`. -/
def qOf (D : CellData) (ed et : ℚ × ℚ × ℚ) (ds ts x0 x1 ta cb : ℚ) : ℚ × ℚ × ℚ :=
  bern D ed et ds ts x0 x1 (x0 * 720 - (D.l : ℚ)) (x1 * 720 - (D.l : ℚ))
    (rowA D.R0 x0) (rowA D.R0 x1) (rowA D.R1 x0) (rowA D.R1 x1) ta cb

/-- The mode-`T` value `K` of the checker: `Φ(1 - cb)` with `Φ` anchored at `ym`. -/
def KOf (D : CellData) (ym cb : ℚ) : ℚ :=
  primQ D.J D.pre (1 - cb) - primQ D.J D.pre ym - pwAffQ D.J ym * (1 - cb - ym)

/-- What an accepted box gives: tangent tables at two bins, and the four corner tests in one of
the two modes. -/
theorem boxOK_spec (D : CellData) (X0 X1 T0 T1 C0 C1 : ℚ)
    (h : boxOK D X0 X1 T0 T1 C0 C1 = true) :
    ∃ di ti : ℕ, di ≤ NBINS ∧ ti ≤ NBINS ∧
      ((cornerTest (qOf D (psiT D.jj di) (psiT D.jj ti) (mkRat di NBINS) (mkRat ti NBINS) X0 X1
            T0 C0) X0 X1 (pwAffQ D.J (1 - C0)) 0 = true ∧
        cornerTest (qOf D (psiT D.jj di) (psiT D.jj ti) (mkRat di NBINS) (mkRat ti NBINS) X0 X1
            T0 C1) X0 X1 (pwAffQ D.J (1 - C0)) 0 = true ∧
        cornerTest (qOf D (psiT D.jj di) (psiT D.jj ti) (mkRat di NBINS) (mkRat ti NBINS) X0 X1
            T1 C0) X0 X1 (pwAffQ D.J (1 - C0)) 0 = true ∧
        cornerTest (qOf D (psiT D.jj di) (psiT D.jj ti) (mkRat di NBINS) (mkRat ti NBINS) X0 X1
            T1 C1) X0 X1 (pwAffQ D.J (1 - C0)) 0 = true) ∨
      (0 < T0 ∧ ∃ ym : ℚ, 0 ≤ ym ∧ ym ≤ 1 ∧
        cornerTest (qOf D (psiT D.jj di) (psiT D.jj ti) (mkRat di NBINS) (mkRat ti NBINS) X0 X1
            T0 C0) X0 X1 (pwAffQ D.J ym) (KOf D ym C0 / T0) = true ∧
        cornerTest (qOf D (psiT D.jj di) (psiT D.jj ti) (mkRat di NBINS) (mkRat ti NBINS) X0 X1
            T0 C1) X0 X1 (pwAffQ D.J ym) (KOf D ym C1 / T0) = true ∧
        cornerTest (qOf D (psiT D.jj di) (psiT D.jj ti) (mkRat di NBINS) (mkRat ti NBINS) X0 X1
            T1 C0) X0 X1 (pwAffQ D.J ym) (KOf D ym C0 / T1) = true ∧
        cornerTest (qOf D (psiT D.jj di) (psiT D.jj ti) (mkRat di NBINS) (mkRat ti NBINS) X0 X1
            T1 C1) X0 X1 (pwAffQ D.J ym) (KOf D ym C1 / T1) = true)) := by
  unfold boxOK at h
  simp only [Bool.or_eq_true, Bool.and_eq_true] at h
  refine ⟨binIdx ((C0 + T0 * X0 + C1 + T1 * X1) / 2), binIdx ((T0 * X0 + T1 * X1) / 2),
    Nat.min_le_left _ _, Nat.min_le_left _ _, ?_⟩
  rcases h with ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ | ⟨h0, ⟨⟨h1, h2⟩, h3⟩, h4⟩
  · exact Or.inl ⟨h1, h2, h3, h4⟩
  · refine Or.inr ⟨of_decide_eq_true h0, _, ?_, ?_, h1, h2, h3, h4⟩
    · exact rdDn_nonneg _ (by
        have := clampQ_le 0 1 ((C0 + T0 * X0 + C1 + T1 * X1) / 2)
        linarith)
    · have h1 := rdDn_le 24 (1 - clampQ 0 1 ((C0 + T0 * X0 + C1 + T1 * X1) / 2))
      have h2 := le_clampQ (show (0 : ℚ) ≤ 1 by norm_num) ((C0 + T0 * X0 + C1 + T1 * X1) / 2)
      linarith

/-! ### An accepted box -/

theorem cellData_l (l z j : ℕ) : (cellData l z j).l = l := by simp only [cellData]
theorem cellData_R0 (l z j : ℕ) : (cellData l z j).R0 = rowC l l z j := by simp only [cellData]
theorem cellData_R1 (l z j : ℕ) : (cellData l z j).R1 = rowC l (l + 1) z j := by
  simp only [cellData]
theorem cellData_jj (l z j : ℕ) : (cellData l z j).jj = j + 1 := by simp only [cellData]
theorem cellData_J_fun (l z j : ℕ) :
    (fun k => (((cellData l z j).J k : ℚ) : ℝ)) = JR l z j := by
  funext k; simp only [cellData, JR]

theorem cellData_pre (l z j : ℕ) {k : ℕ} (hk : k ≤ 719) :
    (((cellData l z j).pre k : ℚ) : ℝ) = preR (fun i => (((cellData l z j).J i : ℚ) : ℝ)) k := by
  simp only [cellData]; exact preArr_getD _ (by omega)

/-- The facts about the cell data used by `boxOK_sound` (proved for `cellData` below). -/
structure CellSpec (D : CellData) (l z j : ℕ) : Prop where
  hl : D.l = l
  hR0 : D.R0 = rowC l l z j
  hR1 : D.R1 = rowC l (l + 1) z j
  hjj : D.jj = j + 1
  hJ : (fun k => ((D.J k : ℚ) : ℝ)) = JR l z j
  hpre : ∀ k ≤ 719, ((D.pre k : ℚ) : ℝ) = preR (JR l z j) k

theorem cellSpec (l z j : ℕ) : CellSpec (cellData l z j) l z j where
  hl := cellData_l l z j
  hR0 := cellData_R0 l z j
  hR1 := cellData_R1 l z j
  hjj := cellData_jj l z j
  hJ := cellData_J_fun l z j
  hpre := fun k hk => by rw [cellData_pre l z j hk, cellData_J_fun]

theorem CellSpec.pwAffQ {D : CellData} {l z j : ℕ} (hD : CellSpec D l z j) (y : ℚ) (hy : 0 ≤ y) :
    ((pwAffQ D.J y : ℚ) : ℝ) = pwAff (JR l z j) (y : ℝ) := by
  rw [pwAffQ_cast _ y hy, hD.hJ]

theorem CellSpec.primQ {D : CellData} {l z j : ℕ} (hD : CellSpec D l z j) (y : ℚ) (hy : 0 ≤ y) :
    ((primQ D.J D.pre y : ℚ) : ℝ) = primR (JR l z j) (y : ℝ) := by
  have h := primQ_cast D.J D.pre (fun k hk => by rw [hD.hpre k hk, hD.hJ]) y hy
  rw [h, hD.hJ]

theorem CellSpec.KOf {D : CellData} {l z j : ℕ} (hD : CellSpec D l z j) {ym cb : ℚ}
    (hym : 0 ≤ ym) (hcb : cb ≤ 1) :
    ((KOf D ym cb : ℚ) : ℝ) = PhiR (JR l z j) (ym : ℝ) (1 - (cb : ℝ)) := by
  have h1 := hD.primQ (1 - cb) (by linarith)
  have h2 := hD.primQ ym hym
  have h3 := hD.pwAffQ ym hym
  simp only [Num.KOf]
  push_cast at h1 ⊢
  rw [h1, h2, h3]
  simp only [PhiR]

theorem mkRat_cast (n d : ℕ) : ((mkRat (n : ℤ) d : ℚ) : ℝ) = (n : ℝ) / (d : ℝ) := by
  rw [Rat.mkRat_eq_div]; push_cast; rfl

/-- **An accepted box**: the inequality of Proposition N holds at every point of the box with
`c ≤ 1 - x` (in the variables `(x, τ, c)`, `t = τ x`). -/
theorem boxOK_sound_spec (l : Fin 720) (z j : Fin 112) (hε : (etaI l).hi < 1)
    {D : CellData} (hD : CellSpec D l z j) {X0 X1 T0 T1 C0 C1 : ℚ}
    (hX0 : (l : ℚ) / 720 ≤ X0) (hX01 : X0 ≤ X1) (hX1 : X1 ≤ ((l : ℚ) + 1) / 720)
    (hT0 : 0 ≤ T0) (hT01 : T0 ≤ T1) (hT1 : T1 ≤ 1)
    (hC0 : 0 ≤ C0) (hC01 : C0 ≤ C1) (hC1 : C1 ≤ 1 - X0)
    (h : boxOK D X0 X1 T0 T1 C0 C1 = true)
    {x τ c : ℝ} (hx : (X0 : ℝ) ≤ x ∧ x ≤ (X1 : ℝ)) (hτ : (T0 : ℝ) ≤ τ ∧ τ ≤ (T1 : ℝ))
    (hc : (C0 : ℝ) ≤ c ∧ c ≤ (C1 : ℝ)) (hcx : c ≤ 1 - x) :
    GoodPt l z j x (τ * x) c := by
  obtain ⟨di, ti, hdi, hti, hmodes⟩ := boxOK_spec _ _ _ _ _ _ _ h
  have hX0q : (0 : ℚ) ≤ X0 := le_trans (div_nonneg (Nat.cast_nonneg _) (by norm_num)) hX0
  -- real versions of the box hypotheses
  have rX0 : (l : ℝ) / 720 ≤ (X0 : ℝ) := by
    have := (Rat.cast_le (K := ℝ)).mpr hX0; push_cast at this; exact this
  have rX1 : (X1 : ℝ) ≤ ((l : ℝ) + 1) / 720 := by
    have := (Rat.cast_le (K := ℝ)).mpr hX1; push_cast at this; exact this
  have rX01 : (X0 : ℝ) ≤ (X1 : ℝ) := Rat.cast_le.mpr hX01
  have rT0 : (0 : ℝ) ≤ (T0 : ℝ) := by exact_mod_cast hT0
  have rT01 : (T0 : ℝ) ≤ (T1 : ℝ) := Rat.cast_le.mpr hT01
  have rT1 : (T1 : ℝ) ≤ 1 := by exact_mod_cast hT1
  have rC0 : (0 : ℝ) ≤ (C0 : ℝ) := by exact_mod_cast hC0
  have rC01 : (C0 : ℝ) ≤ (C1 : ℝ) := Rat.cast_le.mpr hC01
  have rC1 : (C1 : ℝ) ≤ 1 - (X0 : ℝ) := by
    have := (Rat.cast_le (K := ℝ)).mpr hC1; push_cast at this; exact this
  have hl0 : (0 : ℝ) ≤ (l : ℝ) := Nat.cast_nonneg _
  have rX0nn : (0 : ℝ) ≤ (X0 : ℝ) := le_trans (div_nonneg hl0 (by norm_num)) rX0
  have hl1 : (l : ℝ) + 1 ≤ 720 := by
    have : (l : ℕ) + 1 ≤ 720 := l.isLt
    exact_mod_cast this
  have hx0 : 0 ≤ x := by linarith [div_nonneg hl0 (show (0 : ℝ) ≤ 720 by norm_num)]
  have hx1 : x ≤ 1 := by
    have : ((l : ℝ) + 1) / 720 ≤ 1 := by rw [div_le_one (by norm_num)]; exact hl1
    linarith
  have hτ0 : 0 ≤ τ := le_trans rT0 hτ.1
  have hτ1 : τ ≤ 1 := le_trans hτ.2 rT1
  have ht0 : 0 ≤ τ * x := mul_nonneg hτ0 hx0
  have htx : τ * x ≤ x := by nlinarith
  have hc0 : 0 ≤ c := le_trans rC0 hc.1
  have hct : c + τ * x ≤ 1 := by linarith
  have hθ0 : 0 ≤ 720 * x - (l : ℝ) := by
    have := mul_le_mul_of_nonneg_left (le_trans rX0 hx.1) (show (0 : ℝ) ≤ 720 by norm_num)
    have e : (720 : ℝ) * ((l : ℝ) / 720) = (l : ℝ) := by ring
    linarith
  have hθ1 : 720 * x - (l : ℝ) ≤ 1 := by
    have := mul_le_mul_of_nonneg_left (le_trans hx.2 rX1) (show (0 : ℝ) ≤ 720 by norm_num)
    have e : (720 : ℝ) * (((l : ℝ) + 1) / 720) = (l : ℝ) + 1 := by ring
    linarith
  have hth0 : 0 ≤ (X0 : ℝ) * 720 - (D.l : ℝ) := by
    rw [hD.hl]
    have := mul_le_mul_of_nonneg_left rX0 (show (0 : ℝ) ≤ 720 by norm_num)
    have e : (720 : ℝ) * ((l : ℝ) / 720) = (l : ℝ) := by ring
    linarith
  have hth1 : (X1 : ℝ) * 720 - (D.l : ℝ) ≤ 1 := by
    rw [hD.hl]
    have := mul_le_mul_of_nonneg_left rX1 (show (0 : ℝ) ≤ 720 by norm_num)
    have e : (720 : ℝ) * (((l : ℝ) + 1) / 720) = (l : ℝ) + 1 := by ring
    linarith
  -- the tangent tables (use an explicit element of `Fin 113`, so that the arguments of `psiT`
  -- are syntactically equal: comparing them up to defeq would unfold the table)
  let jS : Fin 113 := ⟨(j : ℕ) + 1, by omega⟩
  have hjS : paperWitness.B jS = paperWitness.B j.succ := by
    congr 1
  have hjj : D.jj = (jS : ℕ) := hD.hjj
  have hphd : psiFun ((τ * x + c) / paperWitness.B j.succ) ≤
      psiHatR (psiT D.jj di) (((mkRat (di : ℤ) NBINS : ℚ) : ℝ)) (c + τ * x) := by
    rw [hjj, mkRat_cast, add_comm (τ * x) c, ← hjS]
    exact psiT_sound jS di hdi (by linarith)
  have hpht : psiFun ((τ * x) / paperWitness.B j.succ) ≤
      psiHatR (psiT D.jj ti) (((mkRat (ti : ℤ) NBINS : ℚ) : ℝ)) (τ * x) := by
    rw [hjj, mkRat_cast, ← hjS]
    exact psiT_sound jS ti hti ht0
  have hed : 0 ≤ (psiT D.jj di).2.1 ∧ 0 ≤ (psiT D.jj di).2.2 := by
    rw [hjj]; exact psiT_slopes jS di hdi
  have het : 0 ≤ (psiT D.jj ti).2.1 ∧ 0 ≤ (psiT D.jj ti).2.2 := by
    rw [hjj]; exact psiT_slopes jS ti hti
  -- the rows
  have hL0 := Lrow_ge l z j l.castSucc hε hx0 hx1 ht0 hc0 hphd hpht
  have hL1 := Lrow_ge l z j l.succ hε hx0 hx1 ht0 hc0 hphd hpht
  rw [Fin.val_castSucc, ← hD.hR0] at hL0
  rw [Fin.val_succ, ← hD.hR1] at hL1
  have hR0 := rowC_signs l l z j
  have hR1 := rowC_signs l (l + 1) z j
  rw [← hD.hR0] at hR0
  rw [← hD.hR1] at hR1
  -- the mean of `J`
  have hJmono : ∀ k < 720, JR l z j k ≤ JR l z j (k + 1) := fun k hk => JR_mono l z j k hk
  have hint := integral_le_of_le (paperWitness.Jfun l z j)
    (fun a b hab hb => OC.Jfun_mono paperWitness l z j hab hb) (JR l z j) hJmono
    (fun ξ h0 h1 => Jfun_le l z j h0 h1) hc0 ht0 hct
  -- from now on the heavy terms are opaque
  unfold GoodPt
  generalize hIJ : (∫ u in (0 : ℝ)..1, paperWitness.Jfun l z j (1 - c - u * (τ * x))) = IJ at hint ⊢
  generalize paperWitness.Lrow l z j l.castSucc x (τ * x) c = L0 at hL0 ⊢
  generalize paperWitness.Lrow l z j l.succ x (τ * x) c = L1 at hL1 ⊢
  generalize psiT D.jj di = ed at hL0 hL1 hed hmodes
  generalize psiT D.jj ti = et at hL0 hL1 het hmodes
  generalize hds : mkRat (di : ℤ) NBINS = ds at hL0 hL1 hmodes
  generalize hts : mkRat (ti : ℤ) NBINS = ts at hL0 hL1 hmodes
  have hθ' : x * 720 - ((D.l : ℕ) : ℝ) = 720 * x - (l : ℝ) := by rw [hD.hl]; ring
  rcases hmodes with ⟨h00, h01, h10, h11⟩ | ⟨hT0pos, ym, hym0, hym1, h00, h01, h10, h11⟩
  · -- mode F: the mean is at most `Ĵ(1 - C0)`
    have hgF := hD.pwAffQ (1 - C0) (by linarith)
    generalize pwAffQ D.J (1 - C0) = gF at h00 h01 h10 h11 hgF
    have hK : ((0 : ℚ) : ℝ) = (0 : ℝ) / (T0 : ℝ) := by simp
    have hK' : ((0 : ℚ) : ℝ) = (0 : ℝ) / (T1 : ℝ) := by simp
    have c00 := cornerOK_of_test _ _ _ _ _ X0 X1 T0 C0 gF 0 0 hK h00
    have c01 := cornerOK_of_test _ _ _ _ _ X0 X1 T0 C1 gF 0 0 hK h01
    have c10 := cornerOK_of_test _ _ _ _ _ X0 X1 T1 C0 gF 0 0 hK' h10
    have c11 := cornerOK_of_test _ _ _ _ _ X0 X1 T1 C1 gF 0 0 hK' h11
    have hbox := box_corner _ _ _ _ _ _ (gF : ℝ) 0 0 _ (X0 : ℝ) (X1 : ℝ) (T0 : ℝ) (T1 : ℝ)
      (C0 : ℝ) (C1 : ℝ) hR0 hR1 hed het le_rfl le_rfl rX0nn rX01 rT0 rT01 rC01
      (Or.inr ⟨rfl, rfl⟩) hth0 hth1 c00 c01 c10 c11 hx hτ hc
    have hmean : IJ ≤ (gF : ℝ) := by
      refine le_trans hint ?_
      rw [hgF]
      push_cast
      exact mean_le_const (JR l z j) hJmono rC0 hc.1 ht0 hct
    simp only [relaxG, hθ'] at hbox
    generalize rowValR D.R0 x c (psiHatR ed (ds : ℝ) (c + τ * x)) (psiHatR et (ts : ℝ) (τ * x)) = V0
      at hbox hL0
    generalize rowValR D.R1 x c (psiHatR ed (ds : ℝ) (c + τ * x)) (psiHatR et (ts : ℝ) (τ * x)) = V1
      at hbox hL1
    have e0 := mul_le_mul_of_nonneg_left hL0 (show 0 ≤ 1 - (720 * x - (l : ℝ)) by linarith)
    have e1 := mul_le_mul_of_nonneg_left hL1 hθ0
    have e2 := mul_le_mul_of_nonneg_left hmean hx0
    have e3 : (1 - (720 * x - (l : ℝ))) * (V0 - x * (gF : ℝ) - (0 + (0 - 0) *
        ((c - (C0 : ℝ)) / ((C1 : ℝ) - (C0 : ℝ)))) / τ - 2 / 10000000) +
        (720 * x - (l : ℝ)) * (V1 - x * (gF : ℝ) - (0 + (0 - 0) *
        ((c - (C0 : ℝ)) / ((C1 : ℝ) - (C0 : ℝ)))) / τ - 2 / 10000000) =
        (1 - (720 * x - (l : ℝ))) * V0 + (720 * x - (l : ℝ)) * V1 -
          (x * (gF : ℝ) + 2 / 10000000) := by ring
    linarith
  · -- mode T: the mean is at most `Ĵ(ym) + K(c)/t`
    have rT0pos : (0 : ℝ) < (T0 : ℝ) := by exact_mod_cast hT0pos
    have hτpos : 0 < τ := lt_of_lt_of_le rT0pos hτ.1
    have rym0 : (0 : ℝ) ≤ (ym : ℝ) := by exact_mod_cast hym0
    have rym1 : (ym : ℝ) ≤ 1 := by exact_mod_cast hym1
    have hK0eq := hD.KOf hym0 (show C0 ≤ 1 by linarith)
    have hK1eq := hD.KOf hym0 (show C1 ≤ 1 by linarith)
    have hg := hD.pwAffQ ym hym0
    have q00 : ((KOf D ym C0 / T0 : ℚ) : ℝ) = ((KOf D ym C0 : ℚ) : ℝ) / (T0 : ℝ) := by push_cast; rfl
    have q01 : ((KOf D ym C1 / T0 : ℚ) : ℝ) = ((KOf D ym C1 : ℚ) : ℝ) / (T0 : ℝ) := by push_cast; rfl
    have q10 : ((KOf D ym C0 / T1 : ℚ) : ℝ) = ((KOf D ym C0 : ℚ) : ℝ) / (T1 : ℝ) := by push_cast; rfl
    have q11 : ((KOf D ym C1 / T1 : ℚ) : ℝ) = ((KOf D ym C1 : ℚ) : ℝ) / (T1 : ℝ) := by push_cast; rfl
    generalize KOf D ym C0 = K0q at h00 h10 q00 q10 hK0eq
    generalize KOf D ym C1 = K1q at h01 h11 q01 q11 hK1eq
    generalize pwAffQ D.J ym = g at h00 h01 h10 h11 hg
    have c00 := cornerOK_of_test _ _ _ _ _ X0 X1 T0 C0 g _ _ q00 h00
    have c01 := cornerOK_of_test _ _ _ _ _ X0 X1 T0 C1 g _ _ q01 h01
    have c10 := cornerOK_of_test _ _ _ _ _ X0 X1 T1 C0 g _ _ q10 h10
    have c11 := cornerOK_of_test _ _ _ _ _ X0 X1 T1 C1 g _ _ q11 h11
    generalize hK0 : ((K0q : ℚ) : ℝ) = K0 at c00 c10 hK0eq
    generalize hK1 : ((K1q : ℚ) : ℝ) = K1 at c01 c11 hK1eq
    have hK0nn : 0 ≤ K0 := by
      rw [hK0eq]; exact PhiR_nonneg _ hJmono ⟨rym0, rym1⟩ ⟨by linarith, by linarith⟩
    have hK1nn : 0 ≤ K1 := by
      rw [hK1eq]; exact PhiR_nonneg _ hJmono ⟨rym0, rym1⟩ ⟨by linarith, by linarith⟩
    have hbox := box_corner _ _ _ _ _ _ (g : ℝ) K0 K1 _ (X0 : ℝ) (X1 : ℝ) (T0 : ℝ) (T1 : ℝ)
      (C0 : ℝ) (C1 : ℝ) hR0 hR1 hed het hK0nn hK1nn rX0nn rX01 rT0 rT01 rC01
      (Or.inl rT0pos) hth0 hth1 c00 c01 c10 c11 hx hτ hc
    simp only [relaxG, hθ'] at hbox
    -- the chord value `Kc ≥ 0`
    generalize hlam : (c - (C0 : ℝ)) / ((C1 : ℝ) - (C0 : ℝ)) = lam at hbox
    have hlam0 : 0 ≤ lam := by rw [← hlam]; exact div_nonneg (by linarith) (by linarith)
    have hlam1 : lam ≤ 1 := by
      rw [← hlam]
      rcases eq_or_lt_of_le rC01 with he | hlt
      · rw [he, sub_self, div_zero]; norm_num
      · rw [div_le_one (by linarith)]; linarith
    have hKcnn : 0 ≤ K0 + (K1 - K0) * lam := by
      have e : K0 + (K1 - K0) * lam = (1 - lam) * K0 + lam * K1 := by ring
      rw [e]
      exact add_nonneg (mul_nonneg (by linarith only [hlam1]) hK0nn) (mul_nonneg hlam0 hK1nn)
    have hmean : x * IJ ≤ x * (g : ℝ) + (K0 + (K1 - K0) * lam) / τ := by
      rcases eq_or_lt_of_le hx0 with hx00 | hxpos
      · rw [← hx00]; simp only [zero_mul, zero_add]
        exact div_nonneg hKcnn hτpos.le
      · have htpos : 0 < τ * x := mul_pos hτpos hxpos
        have hm := mean_le (JR l z j) hJmono (ym := (ym : ℝ)) (c0 := (C0 : ℝ)) (c1 := (C1 : ℝ))
          ⟨rym0, rym1⟩ rC0 hc.1 hc.2 (by linarith) htpos hct
        rw [← hK0eq, ← hK1eq, ← hg, hlam] at hm
        have hm2 := le_trans hint hm
        have h3 := mul_le_mul_of_nonneg_left hm2 hx0
        have e : x * ((g : ℝ) + (K0 + (K1 - K0) * lam) / (τ * x)) =
            x * (g : ℝ) + (K0 + (K1 - K0) * lam) / τ := by
          rw [mul_add, mul_div_assoc', mul_comm τ x, ← div_div, mul_div_cancel_left₀ _ hxpos.ne']
        rw [e] at h3
        exact h3
    generalize rowValR D.R0 x c (psiHatR ed (ds : ℝ) (c + τ * x)) (psiHatR et (ts : ℝ) (τ * x)) = V0
      at hbox hL0
    generalize rowValR D.R1 x c (psiHatR ed (ds : ℝ) (c + τ * x)) (psiHatR et (ts : ℝ) (τ * x)) = V1
      at hbox hL1
    have e0 := mul_le_mul_of_nonneg_left hL0 (show 0 ≤ 1 - (720 * x - (l : ℝ)) by linarith)
    have e1 := mul_le_mul_of_nonneg_left hL1 hθ0
    have e3 : (1 - (720 * x - (l : ℝ))) * (V0 - x * (g : ℝ) - (K0 + (K1 - K0) * lam) / τ -
        2 / 10000000) + (720 * x - (l : ℝ)) * (V1 - x * (g : ℝ) - (K0 + (K1 - K0) * lam) / τ -
        2 / 10000000) =
        (1 - (720 * x - (l : ℝ))) * V0 + (720 * x - (l : ℝ)) * V1 -
          (x * (g : ℝ) + (K0 + (K1 - K0) * lam) / τ + 2 / 10000000) := by ring
    linarith only [e0, e1, hmean, hbox, e3]

/-! ### The cover -/

-- The equation lemmas of `cover` are stated explicitly and proved by `rfl` (generating them with
-- `unfold`/`rw [cover]` makes Lean unfold the tables used by `boxOK`).
theorem cover_zero_eq (D : CellData) (X0 X1 T0 T1 C0 C1' : ℚ) : cover D 0 X0 X1 T0 T1 C0 C1' =
    (if 1 - X0 < C0 then true else
      if boxOK D X0 X1 T0 T1 C0 (min C1' (1 - X0)) then true else false) :=
  rfl

theorem cover_succ_eq (D : CellData) (n : ℕ) (X0 X1 T0 T1 C0 C1' : ℚ) :
    cover D (n + 1) X0 X1 T0 T1 C0 C1' =
    (if 1 - X0 < C0 then true else if boxOK D X0 X1 T0 T1 C0 (min C1' (1 - X0)) then true else
      if X1 - X0 ≤ (T1 - T0) * X1 ∧ min C1' (1 - X0) - C0 ≤ (T1 - T0) * X1 then
        (cover D n X0 X1 T0 ((T0 + T1) / 2) C0 (min C1' (1 - X0)) &&
          cover D n X0 X1 ((T0 + T1) / 2) T1 C0 (min C1' (1 - X0)))
      else if X1 - X0 ≤ min C1' (1 - X0) - C0 then
        (cover D n X0 X1 T0 T1 C0 ((C0 + min C1' (1 - X0)) / 2) &&
          cover D n X0 X1 T0 T1 ((C0 + min C1' (1 - X0)) / 2) (min C1' (1 - X0)))
      else
        (cover D n X0 ((X0 + X1) / 2) T0 T1 C0 (min C1' (1 - X0)) &&
          cover D n ((X0 + X1) / 2) X1 T0 T1 C0 (min C1' (1 - X0)))) :=
  rfl

/-- **Soundness of the adaptive cover**: if `cover D fuel …` accepts, the inequality holds at every
point of the box with `c ≤ 1 - x`. -/
theorem cover_sound (l : Fin 720) (z j : Fin 112) (hε : (etaI l).hi < 1) {D : CellData}
    (hD : CellSpec D l z j) (fuel : ℕ) :
    ∀ (X0 X1 T0 T1 C0 C1' : ℚ), (l : ℚ) / 720 ≤ X0 → X0 ≤ X1 → X1 ≤ ((l : ℚ) + 1) / 720 →
      0 ≤ T0 → T0 ≤ T1 → T1 ≤ 1 → 0 ≤ C0 → cover D fuel X0 X1 T0 T1 C0 C1' = true →
      ∀ x τ c : ℝ, (X0 : ℝ) ≤ x → x ≤ (X1 : ℝ) → (T0 : ℝ) ≤ τ → τ ≤ (T1 : ℝ) → (C0 : ℝ) ≤ c →
        c ≤ (C1' : ℝ) → c ≤ 1 - x → GoodPt l z j x (τ * x) c := by
  induction fuel with
  | zero =>
    intro X0 X1 T0 T1 C0 C1' hX0 hX01 hX1 hT0 hT01 hT1 hC0 h x τ c hx0 hx1 hτ0 hτ1 hc0 hc1 hcx
    have hC1c : c ≤ ((min C1' (1 - X0) : ℚ) : ℝ) := by push_cast; exact le_min hc1 (by linarith)
    have hfeas : ¬ (1 - X0 < C0) := by
      intro h1
      have : ((1 - X0 : ℚ) : ℝ) < (C0 : ℝ) := Rat.cast_lt.mpr h1
      push_cast at this; linarith
    have hC01 : C0 ≤ min C1' (1 - X0) :=
      le_min (Rat.cast_le.mp (le_trans hc0 hc1)) (le_of_not_gt hfeas)
    have hbox : boxOK D X0 X1 T0 T1 C0 (min C1' (1 - X0)) = true →
        GoodPt l z j x (τ * x) c := fun h2 =>
      boxOK_sound_spec l z j hε hD hX0 hX01 hX1 hT0 hT01 hT1 hC0 hC01 (min_le_right _ _) h2
        ⟨hx0, hx1⟩ ⟨hτ0, hτ1⟩ ⟨hc0, hC1c⟩ hcx
    rw [cover_zero_eq, if_neg hfeas] at h
    by_cases h2 : boxOK D X0 X1 T0 T1 C0 (min C1' (1 - X0)) = true
    · exact hbox h2
    · rw [if_neg h2] at h; exact absurd h (by simp)
  | succ n ih =>
    intro X0 X1 T0 T1 C0 C1' hX0 hX01 hX1 hT0 hT01 hT1 hC0 h x τ c hx0 hx1 hτ0 hτ1 hc0 hc1 hcx
    have hC1c : c ≤ ((min C1' (1 - X0) : ℚ) : ℝ) := by push_cast; exact le_min hc1 (by linarith)
    have hfeas : ¬ (1 - X0 < C0) := by
      intro h1
      have : ((1 - X0 : ℚ) : ℝ) < (C0 : ℝ) := Rat.cast_lt.mpr h1
      push_cast at this; linarith
    have hC01 : C0 ≤ min C1' (1 - X0) :=
      le_min (Rat.cast_le.mp (le_trans hc0 hc1)) (le_of_not_gt hfeas)
    have hbox : boxOK D X0 X1 T0 T1 C0 (min C1' (1 - X0)) = true →
        GoodPt l z j x (τ * x) c := fun h2 =>
      boxOK_sound_spec l z j hε hD hX0 hX01 hX1 hT0 hT01 hT1 hC0 hC01 (min_le_right _ _) h2
        ⟨hx0, hx1⟩ ⟨hτ0, hτ1⟩ ⟨hc0, hC1c⟩ hcx
    rw [cover_succ_eq, if_neg hfeas] at h
    by_cases h2 : boxOK D X0 X1 T0 T1 C0 (min C1' (1 - X0)) = true
    · exact hbox h2
    rw [if_neg h2] at h
    by_cases h3 : X1 - X0 ≤ (T1 - T0) * X1 ∧ min C1' (1 - X0) - C0 ≤ (T1 - T0) * X1
    · -- split in `τ`
      rw [if_pos h3, Bool.and_eq_true] at h
      obtain ⟨hA, hB⟩ := h
      rcases le_total τ (((T0 + T1) / 2 : ℚ) : ℝ) with hm | hm
      · exact ih _ _ _ _ _ _ hX0 hX01 hX1 hT0 (by linarith) (by linarith) hC0 hA x τ c hx0 hx1
          hτ0 hm hc0 hC1c hcx
      · exact ih _ _ _ _ _ _ hX0 hX01 hX1 (by linarith) (by linarith) hT1 hC0 hB x τ c hx0 hx1
          hm hτ1 hc0 hC1c hcx
    rw [if_neg h3] at h
    by_cases h4 : X1 - X0 ≤ min C1' (1 - X0) - C0
    · -- split in `c`
      rw [if_pos h4, Bool.and_eq_true] at h
      obtain ⟨hA, hB⟩ := h
      rcases le_total c (((C0 + min C1' (1 - X0)) / 2 : ℚ) : ℝ) with hm | hm
      · exact ih _ _ _ _ _ _ hX0 hX01 hX1 hT0 hT01 hT1 hC0 hA x τ c hx0 hx1 hτ0 hτ1 hc0 hm hcx
      · exact ih _ _ _ _ _ _ hX0 hX01 hX1 hT0 hT01 hT1 (by linarith) hB x τ c hx0 hx1 hτ0 hτ1 hm
          hC1c hcx
    · -- split in `x`
      rw [if_neg h4, Bool.and_eq_true] at h
      obtain ⟨hA, hB⟩ := h
      rcases le_total x (((X0 + X1) / 2 : ℚ) : ℝ) with hm | hm
      · exact ih _ _ _ _ _ _ hX0 (by linarith) (by linarith) hT0 hT01 hT1 hC0 hA x τ c hx0 hm
          hτ0 hτ1 hc0 hC1c hcx
      · exact ih _ _ _ _ _ _ (by linarith) (by linarith) hX1 hT0 hT01 hT1 hC0 hB x τ c hm hx1
          hτ0 hτ1 hc0 hC1c hcx

/-! ### Cells and slabs -/

/-- **Soundness of the check of one cell** `(l, z, j)`. -/
theorem cellOK_sound (l : Fin 720) (z j : Fin 112) (hε : (etaI l).hi < 1)
    (h : cellOK l z j = true) {x τ c : ℝ} (hx0 : (l : ℝ) / 720 ≤ x) (hx1 : x ≤ ((l : ℝ) + 1) / 720)
    (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1) (hc0 : 0 ≤ c) (hcx : c ≤ 1 - x) : GoodPt l z j x (τ * x) c := by
  unfold cellOK at h
  have e0 : ((mkRat ((l : ℕ) : ℤ) 720 : ℚ) : ℝ) = (l : ℝ) / 720 := by
    rw [mkRat_cast]; norm_num
  have e1 : ((mkRat (((l : ℕ) + 1 : ℕ) : ℤ) 720 : ℚ) : ℝ) = ((l : ℝ) + 1) / 720 := by
    rw [mkRat_cast]; push_cast; norm_num
  have q0 : ((l : ℕ) : ℚ) / 720 ≤ mkRat ((l : ℕ) : ℤ) 720 := by
    rw [Rat.mkRat_eq_div]; push_cast; exact le_rfl
  have q1 : mkRat (((l : ℕ) + 1 : ℕ) : ℤ) 720 ≤ (((l : ℕ) : ℚ) + 1) / 720 := by
    rw [Rat.mkRat_eq_div]; push_cast; exact le_rfl
  have q01 : mkRat ((l : ℕ) : ℤ) 720 ≤ mkRat (((l : ℕ) + 1 : ℕ) : ℤ) 720 := by
    rw [Rat.mkRat_eq_div, Rat.mkRat_eq_div]; push_cast
    exact div_le_div_of_nonneg_right (by linarith) (by norm_num)
  have hl1 : (l : ℝ) + 1 ≤ 720 := by
    have : (l : ℕ) + 1 ≤ 720 := l.isLt
    exact_mod_cast this
  refine cover_sound l z j hε (cellSpec l z j) coverFuel _ _ _ _ _ _ q0 q01 q1 le_rfl
    zero_le_one le_rfl le_rfl h x τ c (by rw [e0]; exact hx0) (by rw [e1]; exact hx1)
    (by simpa using hτ0) (by simpa using hτ1) (by simpa using hc0) ?_ hcx
  push_cast
  rw [mkRat_cast]
  linarith

/-- **Soundness of the check of one slab**: `slabOK l = true` implies the inequality of
Proposition N on the slab `I_l`, for all pairs of types and all points of the domain. -/
theorem slabOK_sound (l : Fin 720) (h : slabOK l = true) (z j : Fin 112) (x t tb : ℝ)
    (hx0 : (l : ℝ) / 720 ≤ x) (hx1 : x ≤ ((l : ℝ) + 1) / 720) (ht0 : 0 ≤ t) (ht1 : t ≤ x)
    (hc0 : 0 ≤ tb) (hc1 : tb ≤ 1 - x) :
    x * (∫ u in (0 : ℝ)..1, paperWitness.Jfun l z j (1 - tb - u * t)) + 2 / 10000000 ≤
      (1 - (720 * x - (l : ℝ))) * paperWitness.Lrow l z j l.castSucc x t tb +
        (720 * x - (l : ℝ)) * paperWitness.Lrow l z j l.succ x t tb := by
  unfold slabOK at h
  rw [Bool.and_eq_true] at h
  obtain ⟨hε, hcells⟩ := h
  have hε' : (etaI l).hi < 1 := of_decide_eq_true hε
  have hcell : cellOK l z j = true := by
    rw [List.all_eq_true] at hcells
    have h1 := hcells z (List.mem_range.mpr z.isLt)
    rw [List.all_eq_true] at h1
    exact h1 j (List.mem_range.mpr j.isLt)
  have hx0' : 0 ≤ x := le_trans (div_nonneg (Nat.cast_nonneg _) (by norm_num)) hx0
  rcases eq_or_lt_of_le hx0' with hxz | hxpos
  · -- `x = 0`: then `t = 0`
    have ht : t = 0 := by linarith
    have := cellOK_sound l z j hε' hcell hx0 hx1 le_rfl zero_le_one hc0 hc1 (τ := 0)
    unfold GoodPt at this
    rw [ht]; simpa using this
  · have hτ : t / x * x = t := div_mul_cancel₀ t hxpos.ne'
    have := cellOK_sound l z j hε' hcell hx0 hx1 (div_nonneg ht0 hx0')
      ((div_le_one hxpos).mpr ht1) hc0 hc1 (τ := t / x)
    unfold GoodPt at this
    rw [hτ] at this
    exact this

/-- `slabsOK a b = true` gives `slabOK l = true` for `a ≤ l < b`. -/
theorem slabsOK_sound (a b : ℕ) (h : slabsOK a b = true) (l : ℕ) (hal : a ≤ l) (hlb : l < b) :
    slabOK l = true := by
  unfold slabsOK at h
  rw [List.all_eq_true] at h
  exact h l (List.mem_range'_1.mpr ⟨hal, by omega⟩)

/-- **Soundness of the checker**: Proposition N for the witness of the paper follows from the
720 Boolean facts `slabOK l = true`. -/
theorem propN_of_slabOK (h : ∀ l : ℕ, l < 720 → slabOK l = true) : PropN paperWitness := by
  intro l z j x t tb hx0 hx1 ht0 ht1 hc0 hc1
  exact slabOK_sound l (h l l.isLt) z j x t tb hx0 hx1 ht0 ht1 hc0 hc1

end ColoringTriangleFree.Num
