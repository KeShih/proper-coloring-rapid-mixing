import ColoringTriangleFree.NumConst

/-!
# Proposition N in Lean: the relaxed rows are lower bounds of the rows `ℒ^{x₀}_{l,z,j}`

* `rowVal_cast`: the checker's `rowVal` is the real `rowValR` on rationals.
* `rowC_signs`: `a2 ≤ 0`, `a5 ≤ 0` and the slopes `e` of the clipped terms are nonnegative.
* `Lrow_ge`: `rowValR (rowC l k z j) x c phd pht ≤ ℒ^{k/720}_{l,z,j}(x, t, c)`.

Proof of `Lrow_ge` (auxiliary material in the namespace `RowsAux`):

1. `RowsAux.Lrow_eq`: the exact identity
   `ℒ = c0 + cr (1-x) + crr (1-x)² + cxc x c + m₀ x ψ((t+c)/B_j) - fsum x ψ((t+c)/B_{j+1})
      + ∑_{a<3} e₀ w_{7+a} min{B_z, e^{-λ_a}((1+λ_a)(s+x) - x ψ(t/B_{j+1}))}`,
   with the real coefficients `c0R`, `crR`, `crrR`, `cxcR`, `fsumR` (expansion of the sums over
   `Fin 10` and `Fin 7`, then `ring`).
2. `RowsAux.*Q_mem`: the intervals computed by `rowC` (named `c0Q`, `crQ`, … here; `rowC_eq`)
   contain these coefficients (chains of the `QI.mem_*` lemmas).
3. `RowsAux.planeC_le`: each clipped term of the relaxed row is below the corresponding term of
   the row (enclosure `elam_bounds` of `e^{-λ}` by `elamTab`).
4. Termwise comparison, using `1-x, (1-x)², x c, x ≥ 0`, `ψ ≥ 1`, `m₀ ≥ 0`, `a5 ≤ 0`.
-/

open ColoringTriangleFree

namespace ColoringTriangleFree.Num

theorem rowVal_cast (R : RowC) (x c phd pht : ℚ) :
    ((rowVal R x c phd pht : ℚ) : ℝ) = rowValR R (x : ℝ) (c : ℝ) (phd : ℝ) (pht : ℝ) := by
  simp only [rowVal, rowA, rowP, planeVal, rowValR, rowAR, rowPR, planeValR]
  push_cast
  ring

theorem rowC_signs (l k z j : ℕ) :
    (rowC l k z j).a2 ≤ 0 ∧ (rowC l k z j).a5 ≤ 0 ∧ 0 ≤ (rowC l k z j).p1.e ∧
      0 ≤ (rowC l k z j).p2.e ∧ 0 ≤ (rowC l k z j).p3.e :=
  ⟨min_le_left _ _, min_le_left _ _, le_max_left _ _, le_max_left _ _, le_max_left _ _⟩

namespace RowsAux

/-! ### The entries of `𝐕` and `𝐌` -/

theorem sum_fin10 (f : Fin 10 → ℝ) :
    ∑ a, f a = f 0 + ∑ a : Fin 6, f (Fin.succ (Fin.castAdd 3 a)) +
      ∑ a : Fin 3, f (Fin.succ (Fin.natAdd 6 a)) := by
  rw [Fin.sum_univ_succ, add_assoc]
  congr 1
  exact Fin.sum_univ_add (fun i : Fin (6 + 3) => f i.succ)

section Entries

variable (W : Witness) (z j : Fin 112) (ε x₀ x t c : ℝ)

theorem Vvec_zero : W.Vvec z ε x₀ x t c j 0 = W.B z.succ := rfl

theorem Vvec_mid (a : Fin 6) :
    W.Vvec z ε x₀ x t c j (Fin.succ (Fin.castAdd 3 a)) =
      W.B z.castSucc * (1 + (W.p z.castSucc - W.PiUp (tangY a) ε x t c j) / QG) := by
  simp only [Witness.Vvec, Fin.cons_succ, Fin.append_left]

theorem Vvec_last (a : Fin 3) :
    W.Vvec z ε x₀ x t c j (Fin.succ (Fin.natAdd 6 a)) =
      min (W.B z.castSucc)
          (Real.exp (-(x₀ * tangU a / (sG + x₀))) *
            ((1 + x₀ * tangU a / (sG + x₀)) * (sG + x) - x * psiFun (t / W.B j.succ))) := by
  simp only [Witness.Vvec, Fin.cons_succ, Fin.append_right]

theorem Mvec_zero : W.Mvec z ε x t c j 0 = W.PiLow x t c j - W.p z.succ := rfl

theorem Mvec_succ (a : Fin 6) :
    W.Mvec z ε x t c j a.succ = W.p z.castSucc - W.PiUp (tangY a) ε x t c j := by
  simp only [Witness.Mvec, Fin.cons_succ]

end Entries

/-! ### The real coefficients of a row and the exact identity -/

/-- `f_a = e₀ w_{1+a} B_z/Q + m_{1+a}`. -/
noncomputable def fR (z : Fin 112) (k : Fin 721) (a : Fin 6) : ℝ :=
  e0G * paperWitness.w z k (Fin.succ (Fin.castAdd 3 a)) / QG * paperWitness.B z.castSucc +
    paperWitness.m z k a.succ

/-- `fsum = ∑ f_a`. -/
noncomputable def fsumR (z : Fin 112) (k : Fin 721) : ℝ := ∑ a, fR z k a

/-- `ws = ∑ f_a ψ'(y_a)`. -/
noncomputable def wsR (z : Fin 112) (k : Fin 721) : ℝ := ∑ a, fR z k a * psiDeriv (tangY a)

/-- `fint = ∑ f_a (ψ(y_a) - y_a ψ'(y_a))`. -/
noncomputable def fintR (z : Fin 112) (k : Fin 721) : ℝ :=
  ∑ a, fR z k a * (psiFun (tangY a) - tangY a * psiDeriv (tangY a))

/-- `c0 = e₀ w₀ B_{z+1} - m₀ p_{z+1} + e₀ B_z ∑_{a<6} w_{1+a} + p_z fsum`. -/
noncomputable def c0R (z : Fin 112) (k : Fin 721) : ℝ :=
  e0G * paperWitness.w z k 0 * paperWitness.B z.succ - paperWitness.m z k 0 * paperWitness.p z.succ +
    e0G * (∑ a : Fin 6, paperWitness.w z k (Fin.succ (Fin.castAdd 3 a))) * paperWitness.B z.castSucc +
    paperWitness.p z.castSucc * fsumR z k

/-- `cr = m₀ - fint - (4/25) ws ℓ_s`. -/
noncomputable def crR (z : Fin 112) (k : Fin 721) : ℝ :=
  paperWitness.m z k 0 - fintR z k - 4 / 25 * wsR z k * ellS

/-- `crr = -ws/s`. -/
noncomputable def crrR (z : Fin 112) (k : Fin 721) : ℝ := -(wsR z k / sG)

/-- `ε g_j/(1-ε) + (4/5) ℓ_s √g_j - 1/s`. -/
noncomputable def innerR (l : Fin 720) (j : Fin 112) : ℝ :=
  epsSlab l / (1 - min (epsSlab l) (sG / bMax sG)) * paperWitness.gap j + 4 / 5 * ellS * Real.sqrt (paperWitness.gap j) -
    1 / sG

/-- `cxc = m₀ (ψ(1/b_max) - 1) + ws (ε g_j/(1-ε) + (4/5) ℓ_s √g_j - 1/s)`. -/
noncomputable def cxcR (l : Fin 720) (z j : Fin 112) (k : Fin 721) : ℝ :=
  paperWitness.m z k 0 * (psiFun (1 / bMax sG) - 1) + wsR z k * innerR l j

/-- `λ_a = x₀ χ_a/(s + x₀)`, `x₀ = k/720`. -/
noncomputable def lamR (k : Fin 721) (a : Fin 3) : ℝ :=
  (k : ℝ) / 720 * tangU a / (sG + (k : ℝ) / 720)

/-- The clipped term `e₀ w_{7+a} min{B_z, e^{-λ_a}((1+λ_a)(s+x) - x ψ(t/B_{j+1}))}` of the row. -/
noncomputable def planeR (z j : Fin 112) (k : Fin 721) (a : Fin 3) (x t : ℝ) : ℝ :=
  e0G * paperWitness.w z k (Fin.succ (Fin.natAdd 6 a)) *
    min (paperWitness.B z.castSucc)
      (Real.exp (-lamR k a) * ((1 + lamR k a) * (sG + x) - x * psiFun (t / paperWitness.B j.succ)))

/-- The row `ℒ^{k/720}_{l,z,j}` as an explicit expression in its coefficients. -/
theorem Lrow_eq (l : Fin 720) (z j : Fin 112) (k : Fin 721) (x t c : ℝ) :
    paperWitness.Lrow l z j k x t c =
      c0R z k + crR z k * (1 - x) + crrR z k * ((1 - x) * (1 - x)) + cxcR l z j k * (x * c) +
        paperWitness.m z k 0 * (x * psiFun ((t + c) / paperWitness.B j.castSucc)) -
        fsumR z k * (x * psiFun ((t + c) / paperWitness.B j.succ)) +
        ∑ a : Fin 3, planeR z j k a x t := by
  simp only [Witness.Lrow, sum_fin10, Fin.sum_univ_succ (n := 6), Vvec_zero, Vvec_mid, Vvec_last,
    Mvec_zero, Mvec_succ]
  simp only [c0R, crR, crrR, cxcR, innerR, fsumR, wsR, fintR, fR, planeR, lamR, Witness.PiUp,
    Witness.PiLow, Witness.Xi, Fin.sum_univ_six, Fin.sum_univ_three]
  ring

/-! ### Constants and witness entries as casts of the checker's rationals -/

theorem memOfEq {a : QI} {x y : ℝ} (h : a.Mem x) (e : x = y) : a.Mem y := e ▸ h

theorem e0Q_cast : ((e0Q : ℚ) : ℝ) = e0G := by unfold e0Q e0G; norm_num

theorem QQ_cast : ((QQ : ℚ) : ℝ) = QG := by unfold QQ QG sG; norm_num

theorem sQ_cast : ((sQ : ℚ) : ℝ) = sG := by unfold sQ sG; norm_num

theorem w_eq (z : Fin 112) (k : Fin 721) (a : Fin 10) :
    paperWitness.w z k a = ((wQ k z a : ℚ) : ℝ) := by
  rw [wQ_cast _ _ _ (by have := k.isLt; omega) z.isLt (by have := a.isLt; omega)]; rfl

theorem m_eq (z : Fin 112) (k : Fin 721) (a : Fin 7) :
    paperWitness.m z k a = ((wQ k z (10 + a) : ℚ) : ℝ) := by
  rw [wQ_cast _ _ _ (by have := k.isLt; omega) z.isLt (by have := a.isLt; omega)]; rfl

theorem m0_eq (z : Fin 112) (k : Fin 721) : paperWitness.m z k 0 = ((wQ k z 10 : ℚ) : ℝ) :=
  m_eq z k 0

theorem w0_eq (z : Fin 112) (k : Fin 721) : paperWitness.w z k 0 = ((wQ k z 0 : ℚ) : ℝ) :=
  w_eq z k 0

theorem w_mid_eq (z : Fin 112) (k : Fin 721) (a : Fin 6) :
    paperWitness.w z k (Fin.succ (Fin.castAdd 3 a)) = ((wQ k z (1 + a) : ℚ) : ℝ) := by
  rw [w_eq, Fin.val_succ, Fin.val_castAdd, Nat.add_comm]

theorem w_mid_eq' (z : Fin 112) (k : Fin 721) (a : Fin 6) {n : ℕ} (hn : 1 + (a : ℕ) = n) :
    paperWitness.w z k (Fin.succ (Fin.castAdd 3 a)) = ((wQ k z n : ℚ) : ℝ) := by
  rw [w_mid_eq, hn]

theorem m_succ_eq (z : Fin 112) (k : Fin 721) (a : Fin 6) :
    paperWitness.m z k a.succ = ((wQ k z (11 + a) : ℚ) : ℝ) := by
  rw [m_eq, Fin.val_succ, show 10 + ((a : ℕ) + 1) = 11 + (a : ℕ) by omega]

theorem w_last_eq (z : Fin 112) (k : Fin 721) (a : Fin 3) :
    paperWitness.w z k (Fin.succ (Fin.natAdd 6 a)) = ((wQ k z (7 + a) : ℚ) : ℝ) := by
  rw [w_eq, Fin.val_succ, Fin.val_natAdd, show 6 + (a : ℕ) + 1 = 7 + (a : ℕ) by omega]

/-! ### The interval computations of `rowC` -/

/-- Enclosure of `fsum`. -/
def fsumQ (k z : ℕ) : QI :=
  QI.add (QI.add (QI.add (fI k z 0) (fI k z 1)) (QI.add (fI k z 2) (fI k z 3)))
    (QI.add (fI k z 4) (fI k z 5))

/-- Enclosure of `ws`. -/
def wsQ (k z : ℕ) : QI :=
  QI.add (QI.add (QI.add (QI.mul (fI k z 0) (dyT 0)) (QI.mul (fI k z 1) (dyT 1)))
      (QI.add (QI.mul (fI k z 2) (dyT 2)) (QI.mul (fI k z 3) (dyT 3))))
    (QI.add (QI.mul (fI k z 4) (dyT 4)) (QI.mul (fI k z 5) (dyT 5)))

/-- Enclosure of `fint`. -/
def fintQ (k z : ℕ) : QI :=
  QI.add (QI.add (QI.add (QI.mul (fI k z 0) (icptT 0)) (QI.mul (fI k z 1) (icptT 1)))
      (QI.add (QI.mul (fI k z 2) (icptT 2)) (QI.mul (fI k z 3) (icptT 3))))
    (QI.add (QI.mul (fI k z 4) (icptT 4)) (QI.mul (fI k z 5) (icptT 5)))

/-- Enclosure of `c0`. -/
def c0Q (k z : ℕ) : QI :=
  QI.add (QI.add (QI.smul (e0Q * wQ k z 0) (BT (z + 1))) (QI.smul (-(wQ k z 10)) (pT (z + 1))))
    (QI.add (QI.smul (e0Q * (wQ k z 1 + wQ k z 2 + wQ k z 3 + wQ k z 4 + wQ k z 5 + wQ k z 6)) (BT z))
      (QI.mul (pT z) (fsumQ k z)))

/-- Enclosure of `cr`. -/
def crQ (k z : ℕ) : QI :=
  QI.addQ (wQ k z 10) (QI.sub (QI.neg (fintQ k z)) (QI.smul (4 / 25) (QI.mul (wsQ k z) small.ell)))

/-- Enclosure of `crr`. -/
def crrQ (k z : ℕ) : QI := QI.smul (-(1 / sQ)) (wsQ k z)

/-- Enclosure of `ε g_j/(1-ε) + (4/5) ℓ_s √g_j - 1/s`. -/
def innerQ (l j : ℕ) : QI :=
  QI.addQ (-(1 / sQ))
    (QI.add (QI.mul (fbI l) (gapT j)) (QI.smul (4 / 5) (QI.mul small.ell (sgapT j))))

/-- Enclosure of `cxc`. -/
def cxcQ (l k z j : ℕ) : QI :=
  QI.add (QI.smul (wQ k z 10) small.lowcross) (QI.mul (wsQ k z) (innerQ l j))

theorem rowC_eq (l k z j : ℕ) : rowC l k z j =
    { a0 := rdDn PL (c0Q k z).lo
      a1 := rdDn PL (crQ k z).lo
      a2 := min 0 (rdDn PL (crrQ k z).lo)
      a3 := rdDn PL (cxcQ l k z j).lo
      a4 := wQ k z 10
      a5 := min 0 (-(rdUp PL (fsumQ k z).hi))
      p1 := planeC k z 0
      p2 := planeC k z 1
      p3 := planeC k z 2 } := rfl

theorem fI_mem (z : Fin 112) (k : Fin 721) (a : Fin 6) : (fI k z a).Mem (fR z k a) := by
  have hB := BT_mem z.castSucc
  rw [Fin.val_castSucc] at hB
  have hc : (0 : ℚ) ≤ e0Q * wQ k z (1 + a) / QQ :=
    div_nonneg (mul_nonneg (by norm_num [e0Q]) (wQ_nonneg _ _ _)) (by norm_num [QQ])
  have key : fR z k a = ((e0Q * wQ k z (1 + a) / QQ : ℚ) : ℝ) * paperWitness.B z.castSucc +
      ((wQ k z (11 + a) : ℚ) : ℝ) := by
    rw [fR, w_mid_eq, m_succ_eq]
    push_cast
    rw [e0Q_cast, QQ_cast]
  rw [key]
  show QI.Mem ⟨(e0Q * wQ k z (1 + a) / QQ) * (BT z).lo + wQ k z (11 + a),
    (e0Q * wQ k z (1 + a) / QQ) * (BT z).hi + wQ k z (11 + a)⟩ _
  generalize e0Q * wQ k z (1 + a) / QQ = cq at hc ⊢
  generalize wQ k z (11 + a) = mq
  have hcR : (0 : ℝ) ≤ (cq : ℝ) := by exact_mod_cast hc
  obtain ⟨h1, h2⟩ := hB
  constructor
  · push_cast
    have := mul_le_mul_of_nonneg_left h1 hcR
    linarith
  · push_cast
    have := mul_le_mul_of_nonneg_left h2 hcR
    linarith

theorem fsumQ_mem (z : Fin 112) (k : Fin 721) : (fsumQ k z).Mem (fsumR z k) :=
  memOfEq (QI.mem_add (QI.mem_add (QI.mem_add (fI_mem z k 0) (fI_mem z k 1))
    (QI.mem_add (fI_mem z k 2) (fI_mem z k 3))) (QI.mem_add (fI_mem z k 4) (fI_mem z k 5)))
    (by rw [fsumR, Fin.sum_univ_six]; ring)

theorem wsQ_mem (z : Fin 112) (k : Fin 721) : (wsQ k z).Mem (wsR z k) :=
  memOfEq (QI.mem_add (QI.mem_add (QI.mem_add (QI.mem_mul (fI_mem z k 0) (dyT_mem 0))
      (QI.mem_mul (fI_mem z k 1) (dyT_mem 1)))
      (QI.mem_add (QI.mem_mul (fI_mem z k 2) (dyT_mem 2)) (QI.mem_mul (fI_mem z k 3) (dyT_mem 3))))
    (QI.mem_add (QI.mem_mul (fI_mem z k 4) (dyT_mem 4)) (QI.mem_mul (fI_mem z k 5) (dyT_mem 5))))
    (by rw [wsR, Fin.sum_univ_six]; ring)

theorem fintQ_mem (z : Fin 112) (k : Fin 721) : (fintQ k z).Mem (fintR z k) :=
  memOfEq (QI.mem_add (QI.mem_add (QI.mem_add (QI.mem_mul (fI_mem z k 0) (icptT_mem 0))
      (QI.mem_mul (fI_mem z k 1) (icptT_mem 1)))
      (QI.mem_add (QI.mem_mul (fI_mem z k 2) (icptT_mem 2))
        (QI.mem_mul (fI_mem z k 3) (icptT_mem 3))))
    (QI.mem_add (QI.mem_mul (fI_mem z k 4) (icptT_mem 4)) (QI.mem_mul (fI_mem z k 5) (icptT_mem 5))))
    (by rw [fintR, Fin.sum_univ_six]; ring)

theorem c0Q_mem (z : Fin 112) (k : Fin 721) : (c0Q k z).Mem (c0R z k) := by
  have hB1 := BT_mem z.succ
  rw [Fin.val_succ] at hB1
  have hp1 := pT_mem z.succ
  rw [Fin.val_succ] at hp1
  have hB0 := BT_mem z.castSucc
  rw [Fin.val_castSucc] at hB0
  have hp0 := pT_mem z.castSucc
  rw [Fin.val_castSucc] at hp0
  refine memOfEq (QI.mem_add (QI.mem_add (QI.mem_smul (e0Q * wQ k z 0) hB1)
    (QI.mem_smul (-(wQ k z 10)) hp1))
    (QI.mem_add (QI.mem_smul (e0Q * (wQ k z 1 + wQ k z 2 + wQ k z 3 + wQ k z 4 + wQ k z 5 +
      wQ k z 6)) hB0) (QI.mem_mul hp0 (fsumQ_mem z k)))) ?_
  rw [c0R, Fin.sum_univ_six, w_mid_eq' z k 0 (n := 1) rfl, w_mid_eq' z k 1 (n := 2) rfl,
    w_mid_eq' z k 2 (n := 3) rfl, w_mid_eq' z k 3 (n := 4) rfl, w_mid_eq' z k 4 (n := 5) rfl,
    w_mid_eq' z k 5 (n := 6) rfl, m0_eq, w0_eq]
  push_cast
  rw [e0Q_cast]
  ring

theorem crQ_mem (z : Fin 112) (k : Fin 721) : (crQ k z).Mem (crR z k) :=
  memOfEq (QI.mem_addQ (wQ k z 10) (QI.mem_sub (QI.mem_neg (fintQ_mem z k))
    (QI.mem_smul (4 / 25) (QI.mem_mul (wsQ_mem z k) ell_mem))))
    (by rw [crR, m0_eq]; push_cast; ring)

theorem crrQ_mem (z : Fin 112) (k : Fin 721) : (crrQ k z).Mem (crrR z k) :=
  memOfEq (QI.mem_smul (-(1 / sQ)) (wsQ_mem z k)) (by rw [crrR]; push_cast; rw [sQ_cast]; ring)

theorem innerQ_mem (l : Fin 720) (j : Fin 112) (hε : (etaI l).hi < 1) :
    (innerQ l j).Mem (innerR l j) :=
  memOfEq (QI.mem_addQ (-(1 / sQ)) (QI.mem_add (QI.mem_mul (fbI_mem l hε) (gapT_mem j))
    (QI.mem_smul (4 / 5) (QI.mem_mul ell_mem (sgapT_mem j)))))
    (by rw [innerR]; push_cast; rw [sQ_cast]; ring)

theorem cxcQ_mem (l : Fin 720) (z j : Fin 112) (k : Fin 721) (hε : (etaI l).hi < 1) :
    (cxcQ l k z j).Mem (cxcR l z j k) :=
  memOfEq (QI.mem_add (QI.mem_smul (wQ k z 10) lowcross_mem)
    (QI.mem_mul (wsQ_mem z k) (innerQ_mem l j hε)))
    (by rw [cxcR, m0_eq])

/-! ### The clipped terms -/

theorem tangUQ_cast (a : Fin 3) : ((tangUQ a : ℚ) : ℝ) = tangU a := by
  match a with
  | 0 => show ((1 : ℚ) : ℝ) = 1; norm_num
  | 1 => show ((15 / 10 : ℚ) : ℝ) = 15 / 10; norm_num
  | 2 => show ((22 / 10 : ℚ) : ℝ) = 22 / 10; norm_num

theorem tangUQ_nonneg (a : ℕ) : 0 ≤ tangUQ a := by
  unfold tangUQ; split <;> norm_num

theorem lamQ_nonneg (k a : ℕ) : 0 ≤ mkRat k 720 * tangUQ a / (sQ + mkRat k 720) := by
  have h1 : (0 : ℚ) ≤ mkRat (k : ℤ) 720 := by rw [Rat.mkRat_eq_div]; positivity
  have h2 : (0 : ℚ) < sQ := by norm_num [sQ]
  exact div_nonneg (mul_nonneg h1 (tangUQ_nonneg a)) (by linarith)

theorem lamQ_cast (k : Fin 721) (a : Fin 3) :
    ((mkRat ((k : ℕ) : ℤ) 720 * tangUQ a / (sQ + mkRat ((k : ℕ) : ℤ) 720) : ℚ) : ℝ) = lamR k a := by
  rw [lamR, Rat.mkRat_eq_div]; push_cast; rw [tangUQ_cast, sQ_cast]

theorem elamTab_getD (k : Fin 721) (a : Fin 3) :
    elamTab.getD (k * 3 + a) (0, 1) =
      (expLo (-(mkRat ((k : ℕ) : ℤ) 720 * tangUQ a / (sQ + mkRat ((k : ℕ) : ℤ) 720))),
        expHi (-(mkRat ((k : ℕ) : ℤ) 720 * tangUQ a / (sQ + mkRat ((k : ℕ) : ℤ) 720)))) := by
  have hk := k.isLt
  have ha := a.isLt
  rw [elamTab, tab_getD _ _ _ _ (by omega)]
  have h1 : (((k : ℕ) * 3 + a : ℕ) : ℤ) / 3 = ((k : ℕ) : ℤ) := by omega
  have h2 : ((k : ℕ) * 3 + a) % 3 = a := by omega
  simp only [h1, h2]

/-- The table `elamTab` encloses `e^{-λ}`, `λ = x₀ χ_a/(s + x₀)`, `x₀ = k/720`. -/
theorem elam_bounds (k : Fin 721) (a : Fin 3) :
    (((elamTab.getD (k * 3 + a) (0, 1)).1 : ℚ) : ℝ) ≤ Real.exp (-lamR k a) ∧
      Real.exp (-lamR k a) ≤ (((elamTab.getD (k * 3 + a) (0, 1)).2 : ℚ) : ℝ) := by
  rw [elamTab_getD, ← lamQ_cast]
  have h0 := lamQ_nonneg k a
  refine ⟨?_, ?_⟩
  · have := expLo_le (-(mkRat ((k : ℕ) : ℤ) 720 * tangUQ a / (sQ + mkRat ((k : ℕ) : ℤ) 720)))
    rw [Rat.cast_neg] at this
    exact this
  · have := le_expHi (-(mkRat ((k : ℕ) : ℤ) 720 * tangUQ a / (sQ + mkRat ((k : ℕ) : ℤ) 720)))
      (by linarith)
    rw [Rat.cast_neg] at this
    exact this

/-- A clipped term of the relaxed row is a lower bound of the corresponding term
`e₀ w_{7+a} min{B_z, e^{-λ}((1+λ)(s+x) - x ψ(t/B_{j+1}))}` of the row. -/
theorem planeC_le (z j : Fin 112) (k : Fin 721) (a : Fin 3) {x t pht : ℝ} (hx : 0 ≤ x)
    (ht : 0 ≤ t) (hpht : psiFun (t / paperWitness.B j.succ) ≤ pht) :
    planeValR (planeC k z a) x pht ≤ planeR z j k a x t := by
  have hψ0 : 0 ≤ psiFun (t / paperWitness.B j.succ) :=
    le_trans zero_le_one (OC.psiFun_ge_one (div_nonneg ht (OC.B_pos _ _).le))
  have hl0 := lamQ_nonneg k a
  have hlR := lamQ_cast k a
  obtain ⟨hel1, hel2⟩ := elam_bounds k a
  have hwp0 : (0 : ℚ) ≤ e0Q * wQ k z (7 + a) :=
    mul_nonneg (by norm_num [e0Q]) (wQ_nonneg _ _ _)
  have hwpR : ((e0Q * wQ k z (7 + a) : ℚ) : ℝ) =
      e0G * paperWitness.w z k (Fin.succ (Fin.natAdd 6 a)) := by
    rw [w_last_eq]; push_cast; rw [e0Q_cast]
  have hB := BT_mem z.castSucc
  rw [Fin.val_castSucc] at hB
  have hC : (planeC k z a).C = rdDn PL (e0Q * wQ k z (7 + a) * (BT z).lo) := rfl
  have hn : (planeC k z a).n = rdDn PL (e0Q * wQ k z (7 + a) *
      (elamTab.getD (k * 3 + a) (0, 1)).1 *
      (1 + mkRat ((k : ℕ) : ℤ) 720 * tangUQ a / (sQ + mkRat ((k : ℕ) : ℤ) 720)) * sQ) := rfl
  have hb : (planeC k z a).b = rdDn PL (e0Q * wQ k z (7 + a) *
      (elamTab.getD (k * 3 + a) (0, 1)).1 *
      (1 + mkRat ((k : ℕ) : ℤ) 720 * tangUQ a / (sQ + mkRat ((k : ℕ) : ℤ) 720))) := rfl
  have he : (planeC k z a).e =
      max 0 (rdUp PL (e0Q * wQ k z (7 + a) * (elamTab.getD (k * 3 + a) (0, 1)).2)) := rfl
  generalize e0Q * wQ k z (7 + a) = wp at hwp0 hwpR hC hn hb he
  generalize mkRat ((k : ℕ) : ℤ) 720 * tangUQ a / (sQ + mkRat ((k : ℕ) : ℤ) 720) = lq
    at hl0 hlR hn hb
  generalize (elamTab.getD (k * 3 + a) (0, 1)).1 = el1 at hel1 hn hb
  generalize (elamTab.getD (k * 3 + a) (0, 1)).2 = el2 at hel2 he
  have hwp0R : (0 : ℝ) ≤ (wp : ℝ) := by exact_mod_cast hwp0
  have hl0R : (0 : ℝ) ≤ lamR k a := by rw [← hlR]; exact_mod_cast hl0
  have hCle : ((planeC k z a).C : ℝ) ≤ (wp : ℝ) * paperWitness.B z.castSucc := by
    rw [hC]
    refine (rdDn_le_cast _ _).trans ?_
    push_cast
    exact mul_le_mul_of_nonneg_left hB.1 hwp0R
  have hnle : ((planeC k z a).n : ℝ) ≤ (wp : ℝ) * Real.exp (-lamR k a) * (1 + lamR k a) * sG := by
    rw [hn]
    refine (rdDn_le_cast _ _).trans ?_
    push_cast
    rw [hlR, sQ_cast]
    have h1 := mul_le_mul_of_nonneg_left hel1 hwp0R
    have h3 := mul_le_mul_of_nonneg_right h1 (show (0 : ℝ) ≤ 1 + lamR k a by linarith)
    exact mul_le_mul_of_nonneg_right h3 OC.sG_pos.le
  have hble : ((planeC k z a).b : ℝ) ≤ (wp : ℝ) * Real.exp (-lamR k a) * (1 + lamR k a) := by
    rw [hb]
    refine (rdDn_le_cast _ _).trans ?_
    push_cast
    rw [hlR]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hel1 hwp0R) (by linarith)
  have hele : (wp : ℝ) * Real.exp (-lamR k a) ≤ ((planeC k z a).e : ℝ) := by
    rw [he]
    push_cast
    refine le_trans ?_ (le_max_right _ _)
    refine le_trans ?_ (le_rdUp_cast _ _)
    push_cast
    exact mul_le_mul_of_nonneg_left hel2 hwp0R
  have hE0 : 0 ≤ (wp : ℝ) * Real.exp (-lamR k a) := mul_nonneg hwp0R (Real.exp_pos _).le
  unfold planeValR planeR
  rw [← hwpR, mul_min_of_nonneg _ _ hwp0R]
  refine min_le_min hCle ?_
  have h1 : (wp : ℝ) * Real.exp (-lamR k a) * psiFun (t / paperWitness.B j.succ) ≤
      ((planeC k z a).e : ℝ) * pht :=
    mul_le_mul hele hpht hψ0 (hE0.trans hele)
  have h2 : x * (((planeC k z a).b : ℝ) - ((planeC k z a).e : ℝ) * pht) ≤
      x * ((wp : ℝ) * Real.exp (-lamR k a) * (1 + lamR k a) -
        (wp : ℝ) * Real.exp (-lamR k a) * psiFun (t / paperWitness.B j.succ)) :=
    mul_le_mul_of_nonneg_left (by linarith) hx
  linarith

end RowsAux

open RowsAux in
/-- The relaxed row is a lower bound of the row `ℒ^{k/720}_{l,z,j}(x, t, c)` of the paper
(`Witness.Lrow`), whenever `phd`, `pht` are upper bounds of `ψ((t+c)/B_{j+1})`, `ψ(t/B_{j+1})`. -/
theorem Lrow_ge (l : Fin 720) (z j : Fin 112) (k : Fin 721) (hε : (etaI l).hi < 1)
    {x t c phd pht : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (ht : 0 ≤ t) (hc : 0 ≤ c)
    (hphd : psiFun ((t + c) / paperWitness.B j.succ) ≤ phd)
    (hpht : psiFun (t / paperWitness.B j.succ) ≤ pht) :
    rowValR (rowC l k z j) x c phd pht ≤ paperWitness.Lrow l z j k x t c := by
  rw [Lrow_eq, Fin.sum_univ_three]
  have hR := rowC_eq l k z j
  -- the coefficients of the relaxed row are lower bounds of those of the row
  have h0 : ((rowC l k z j).a0 : ℝ) ≤ c0R z k := by
    rw [hR]; exact (rdDn_le_cast PL _).trans (c0Q_mem z k).1
  have h1 : ((rowC l k z j).a1 : ℝ) ≤ crR z k := by
    rw [hR]; exact (rdDn_le_cast PL _).trans (crQ_mem z k).1
  have h2 : ((rowC l k z j).a2 : ℝ) ≤ crrR z k := by
    rw [hR]
    push_cast
    exact (min_le_right _ _).trans ((rdDn_le_cast PL _).trans (crrQ_mem z k).1)
  have h3 : ((rowC l k z j).a3 : ℝ) ≤ cxcR l z j k := by
    rw [hR]; exact (rdDn_le_cast PL _).trans (cxcQ_mem l z j k hε).1
  have h4 : ((rowC l k z j).a4 : ℝ) = paperWitness.m z k 0 := by
    rw [hR, m0_eq]
  have h5 : ((rowC l k z j).a5 : ℝ) ≤ -fsumR z k := by
    rw [hR]
    push_cast
    refine (min_le_right _ _).trans ?_
    have := le_rdUp_cast PL (fsumQ k z).hi
    have := (fsumQ_mem z k).2
    linarith
  have h5' : ((rowC l k z j).a5 : ℝ) ≤ 0 := by exact_mod_cast (rowC_signs l k z j).2.1
  have hp1 : planeValR (rowC l k z j).p1 x pht ≤ planeR z j k 0 x t := by
    rw [hR]; exact planeC_le z j k 0 hx0 ht hpht
  have hp2 : planeValR (rowC l k z j).p2 x pht ≤ planeR z j k 1 x t := by
    rw [hR]; exact planeC_le z j k 1 hx0 ht hpht
  have hp3 : planeValR (rowC l k z j).p3 x pht ≤ planeR z j k 2 x t := by
    rw [hR]; exact planeC_le z j k 2 hx0 ht hpht
  -- signs of the variable factors
  have hm0 : 0 ≤ paperWitness.m z k 0 := paperWitness.m_nonneg z k 0
  have hψJ : 1 ≤ psiFun ((t + c) / paperWitness.B j.castSucc) :=
    OC.psiFun_ge_one (div_nonneg (add_nonneg ht hc) (OC.B_pos _ _).le)
  have hψd : 1 ≤ psiFun ((t + c) / paperWitness.B j.succ) :=
    OC.psiFun_ge_one (div_nonneg (add_nonneg ht hc) (OC.B_pos _ _).le)
  have h1x : 0 ≤ 1 - x := by linarith
  -- termwise comparison
  have e1 := mul_le_mul_of_nonneg_right h1 h1x
  have e2 := mul_le_mul_of_nonneg_right h2 (mul_nonneg h1x h1x)
  have e3 := mul_le_mul_of_nonneg_right h3 (mul_nonneg hx0 hc)
  have e4 : x * ((rowC l k z j).a4 : ℝ) ≤
      paperWitness.m z k 0 * (x * psiFun ((t + c) / paperWitness.B j.castSucc)) := by
    rw [h4]
    have := mul_le_mul_of_nonneg_left hψJ (mul_nonneg hm0 hx0)
    linarith
  have e5 : x * (((rowC l k z j).a5 : ℝ) * phd) ≤
      -fsumR z k * (x * psiFun ((t + c) / paperWitness.B j.succ)) := by
    have i1 := mul_le_mul_of_nonpos_left hphd h5'
    have i2 := mul_le_mul_of_nonneg_right h5 (le_trans zero_le_one hψd)
    have := mul_le_mul_of_nonneg_left (i1.trans i2) hx0
    linarith
  unfold rowValR rowAR rowPR
  linarith

end ColoringTriangleFree.Num
