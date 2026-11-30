import ColoringTriangleFree.NumKernelSound

/-!
# Proposition N in Lean: the witness of the paper as a term `paperWitness : Witness`

The data are the generated literals of `NumData.lean` (from `verification/witness.json`):
`ς_z = bandNat z / 10^4`, `w_z(k/720)_a = wNat k z a / 10^8` (`a < 10`),
`m_z(k/720)_a = wNat k z (10 + a) / 10^8` (`a < 7`), and `h_z` is the piecewise affine
interpolant of the knot values `hNat z k / 10^8`, where `hNat z k` is the sum of the ten numbers
`wNat k z a`, `a < 10`.
-/

open ColoringTriangleFree

namespace ColoringTriangleFree.Num

/-! ### The piecewise affine interpolant -/

/-- `pwAff` written with its segment index. -/
private theorem pwAff_eq_of_idx (f : ℕ → ℝ) (x : ℝ) {m : ℕ} (hm : min 719 ⌊720 * x⌋₊ = m) :
    pwAff f x = (1 - (720 * x - (m : ℝ))) * f m + (720 * x - (m : ℝ)) * f (m + 1) := by
  unfold pwAff
  rw [hm]

/-- On `[0,1]` the segment index `m` of `pwAff` satisfies `m ≤ 719` and `m ≤ 720 x ≤ m + 1`. -/
private theorem pwAff_idx {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    min 719 ⌊720 * x⌋₊ ≤ 719 ∧ ((min 719 ⌊720 * x⌋₊ : ℕ) : ℝ) ≤ 720 * x ∧
      720 * x ≤ ((min 719 ⌊720 * x⌋₊ : ℕ) : ℝ) + 1 := by
  obtain ⟨h0, h1⟩ := hx
  have h720 : 0 ≤ 720 * x := by linarith
  refine ⟨min_le_left _ _, ?_, ?_⟩
  · calc ((min 719 ⌊720 * x⌋₊ : ℕ) : ℝ) ≤ (⌊720 * x⌋₊ : ℝ) := by
          exact_mod_cast min_le_right _ _
      _ ≤ 720 * x := Nat.floor_le h720
  · rcases le_or_gt ⌊720 * x⌋₊ 719 with h | h
    · rw [min_eq_right h]
      exact (Nat.lt_floor_add_one _).le
    · rw [min_eq_left h.le]
      push_cast
      linarith

theorem pwAff_seg (f : ℕ → ℝ) {l : ℕ} (hl : l < 720) {x : ℝ} (h0 : (l : ℝ) / 720 ≤ x)
    (h1 : x ≤ ((l : ℝ) + 1) / 720) :
    pwAff f x = (1 - (720 * x - (l : ℝ))) * f l + (720 * x - (l : ℝ)) * f (l + 1) := by
  have hx0 : (l : ℝ) ≤ 720 * x := by
    rw [div_le_iff₀ (by norm_num)] at h0
    linarith
  have hx1 : 720 * x ≤ (l : ℝ) + 1 := by
    rw [le_div_iff₀ (by norm_num)] at h1
    linarith
  have hpos : (0 : ℝ) ≤ 720 * x := le_trans (Nat.cast_nonneg l) hx0
  rcases lt_or_eq_of_le hx1 with hlt | heq
  · have hfl : ⌊720 * x⌋₊ = l := (Nat.floor_eq_iff hpos).2 ⟨hx0, hlt⟩
    exact pwAff_eq_of_idx f x (by rw [hfl]; omega)
  · have hfl : ⌊720 * x⌋₊ = l + 1 := by
      rw [heq]
      exact_mod_cast Nat.floor_natCast (R := ℝ) (l + 1)
    by_cases hl' : l + 1 ≤ 719
    · rw [pwAff_eq_of_idx f x (m := l + 1) (by rw [hfl]; omega), heq]
      push_cast
      ring
    · exact pwAff_eq_of_idx f x (by rw [hfl]; omega)

theorem pwAff_knot (f : ℕ → ℝ) {k : ℕ} (hk : k ≤ 720) : pwAff f ((k : ℝ) / 720) = f k := by
  rcases lt_or_eq_of_le hk with hk' | rfl
  · have h1 : (k : ℝ) / 720 ≤ ((k : ℝ) + 1) / 720 := by
      apply div_le_div_of_nonneg_right _ (by norm_num)
      linarith
    rw [pwAff_seg f hk' le_rfl h1]
    have : 720 * ((k : ℝ) / 720) = k := by field_simp
    rw [this]
    ring
  · have h := pwAff_seg f (l := 719) (x := ((720 : ℕ) : ℝ) / 720) (by norm_num) (by norm_num)
      (by norm_num)
    rw [h]
    norm_num

theorem pwAff_monotoneOn (f : ℕ → ℝ) (hf : ∀ k < 720, f k ≤ f (k + 1)) :
    MonotoneOn (pwAff f) (Set.Icc 0 1) := by
  have hfm : ∀ i j, i ≤ j → j ≤ 720 → f i ≤ f j := by
    intro i j hij
    induction j, hij using Nat.le_induction with
    | base => intro _; exact le_rfl
    | succ n hin ih =>
      intro hn
      exact (ih (by omega)).trans (hf n (by omega))
  intro x hx y hy hxy
  obtain ⟨hmx, hx0, hx1⟩ := pwAff_idx hx
  obtain ⟨hmy, hy0, hy1⟩ := pwAff_idx hy
  have hle : min 719 ⌊720 * x⌋₊ ≤ min 719 ⌊720 * y⌋₊ :=
    min_le_min_left _ (Nat.floor_le_floor (by linarith))
  rw [pwAff_eq_of_idx f x rfl, pwAff_eq_of_idx f y rfl]
  generalize min 719 ⌊720 * x⌋₊ = mx at hmx hx0 hx1 hle
  generalize min 719 ⌊720 * y⌋₊ = my at hmy hy0 hy1 hle
  rcases eq_or_lt_of_le hle with heq | hlt
  · subst heq
    have h := hf mx (by omega)
    nlinarith [mul_nonneg (sub_nonneg.2 hxy) (sub_nonneg.2 h)]
  · have hx' := hf mx (by omega)
    have hy' := hf my (by omega)
    have h2 : f (mx + 1) ≤ f my := hfm _ _ hlt (by omega)
    nlinarith [mul_nonneg (sub_nonneg.2 hx1) (sub_nonneg.2 hx'),
      mul_nonneg (sub_nonneg.2 hy0) (sub_nonneg.2 hy')]

theorem le_pwAff (f : ℕ → ℝ) {a : ℝ} (ha : ∀ k ≤ 720, a ≤ f k) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    a ≤ pwAff f x := by
  obtain ⟨hm, h0, h1⟩ := pwAff_idx hx
  rw [pwAff_eq_of_idx f x rfl]
  generalize min 719 ⌊720 * x⌋₊ = m at hm h0 h1
  have e0 := ha m (by omega)
  have e1 := ha (m + 1) (by omega)
  nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 e0),
    mul_nonneg (sub_nonneg.2 h0) (sub_nonneg.2 e1)]

theorem pwAff_le (f : ℕ → ℝ) {a : ℝ} (ha : ∀ k ≤ 720, f k ≤ a) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    pwAff f x ≤ a := by
  obtain ⟨hm, h0, h1⟩ := pwAff_idx hx
  rw [pwAff_eq_of_idx f x rfl]
  generalize min 719 ⌊720 * x⌋₊ = m at hm h0 h1
  have e0 := ha m (by omega)
  have e1 := ha (m + 1) (by omega)
  nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 e0),
    mul_nonneg (sub_nonneg.2 h0) (sub_nonneg.2 e1)]

/-! ### Facts about the data

The finite checks are Boolean functions that walk the generated lists once (an outer walk over the
`721` knots, an inner walk over the `112` types); they are evaluated by the kernel
(`decide +kernel`, with GMP-accelerated `Nat` arithmetic), and the stated facts are derived from
them.  The arithmetic in these functions is written with `Nat.add`, `Nat.mul`, `Nat.mod`,
`Nat.shiftRight`, `Nat.ble`, `Nat.beq` directly (definitionally equal to the notation used in
`NumChecker.lean`), which avoids unfolding the instances in the kernel. -/

/-- `wNat k z a` with the instances unfolded, for the packed number `n = wPackList[k]`. -/
private def wExt (n z a : ℕ) : ℕ :=
  Nat.mod (Nat.shiftRight n (Nat.mul 32 (Nat.add (Nat.mul 17 z) a))) 4294967296

/-- The height `∑_{a<10} W[k][z][a]`, read off the packed number `n = wPackList[k]`. -/
private def hOfPack (n z : ℕ) : ℕ :=
  Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add
    (wExt n z 0) (wExt n z 1)) (wExt n z 2)) (wExt n z 3)) (wExt n z 4)) (wExt n z 5))
    (wExt n z 6)) (wExt n z 7)) (wExt n z 8)) (wExt n z 9)

private theorem hNat_eq_hOfPack (z k : ℕ) : hNat z k = hOfPack (wPackList.getD k 0) z := rfl

/-- The field number `k` of the packed number `h = hPackList[z]`. -/
private def hExt (h k : ℕ) : ℕ := Nat.mod (Nat.shiftRight h (Nat.mul 32 k)) 4294967296

private theorem hExt_eq (h k : ℕ) : (h >>> (32 * k)) % 4294967296 = hExt h k := rfl

/-- `allIdx p i l = true` iff `p (i + k) l[k] = true` for all `k < l.length`. -/
private def allIdx (p : ℕ → ℕ → Bool) : ℕ → List ℕ → Bool
  | _, [] => true
  | i, n :: t => p i n && allIdx p (i + 1) t

private theorem allIdx_spec (p : ℕ → ℕ → Bool) :
    ∀ (l : List ℕ) (i : ℕ), allIdx p i l = true → ∀ k < l.length, p (i + k) (l.getD k 0) = true
  | [], _, _, k, hk => absurd hk (Nat.not_lt_zero _)
  | n :: t, i, h, k, hk => by
    simp only [allIdx, Bool.and_eq_true] at h
    cases k with
    | zero => simpa using h.1
    | succ k =>
      have := allIdx_spec p t (i + 1) h.2 k (by simpa using hk)
      rw [show i + (k + 1) = i + 1 + k by omega]
      simpa using this

private theorem wPackList_length : wPackList.length = 721 := by decide +kernel

private theorem hPackList_length : hPackList.length = 112 := by decide +kernel

/-- `hNat z k` agrees with the field `k` of `hPackList[z]` (`k ≤ 720`, `z < 112`). -/
private def chkHJson : Bool :=
  allIdx (fun k n => allIdx (fun z h => Nat.beq (hOfPack n z) (hExt h k)) 0 hPackList) 0 wPackList

private theorem chkHJson_eq : chkHJson = true := by decide +kernel

/-- Bounds of the fields of `hPackList` (`k ≤ 720`, `z < 112`). -/
private def chkJBounds : Bool :=
  allIdx (fun k _ => allIdx (fun _ h =>
    Nat.ble 200000 (hExt h k) && Nat.ble (hExt h k) 100000000) 0 hPackList) 0 wPackList

private theorem chkJBounds_eq : chkJBounds = true := by decide +kernel

/-- Monotonicity of the fields of `hPackList` (`k < 720`, `z < 112`). -/
private def chkJMono : Bool :=
  allIdx (fun k _ => allIdx (fun _ h =>
    Nat.ble (hExt h k) (hExt h (Nat.add k 1))) 0 hPackList) 0 wPackList.tail

private theorem chkJMono_eq : chkJMono = true := by decide +kernel

/-- `hNat z k` is the field `k` of `hPackList[z]`. -/
private theorem hNat_eq_hExt (z k : ℕ) (hz : z < 112) (hk : k ≤ 720) :
    hNat z k = hExt (hPackList.getD z 0) k := by
  have h := allIdx_spec _ wPackList 0 chkHJson_eq k (by rw [wPackList_length]; omega)
  have h2 := allIdx_spec _ hPackList 0 h z (by rw [hPackList_length]; omega)
  simp only [Nat.zero_add] at h2
  rw [hNat_eq_hOfPack]
  exact Nat.eq_of_beq_eq_true h2

theorem bandNat_zero : bandNat 0 = 0 := by decide +kernel

theorem bandNat_last : bandNat 112 = 20000 := by decide +kernel

theorem bandNat_lt (z : ℕ) (hz : z < 112) : bandNat z < bandNat (z + 1) := by
  have h : ∀ z, z < 112 → bandNat z < bandNat (z + 1) := by decide +kernel
  exact h z hz

theorem hNat_mono (z k : ℕ) (hz : z < 112) (hk : k < 720) : hNat z k ≤ hNat z (k + 1) := by
  have h := allIdx_spec _ wPackList.tail 0 chkJMono_eq k
    (by rw [List.length_tail, wPackList_length]; omega)
  have h2 := allIdx_spec _ hPackList 0 h z (by rw [hPackList_length]; omega)
  simp only [Nat.zero_add] at h2
  rw [hNat_eq_hExt z k hz hk.le, hNat_eq_hExt z (k + 1) hz hk]
  exact Nat.le_of_ble_eq_true h2

theorem hNat_lower (z k : ℕ) (hz : z < 112) (hk : k ≤ 720) : 200000 ≤ hNat z k := by
  have h := allIdx_spec _ wPackList 0 chkJBounds_eq k (by rw [wPackList_length]; omega)
  have h2 := allIdx_spec _ hPackList 0 h z (by rw [hPackList_length]; omega)
  simp only [Nat.zero_add, Bool.and_eq_true] at h2
  rw [hNat_eq_hExt z k hz hk]
  exact Nat.le_of_ble_eq_true h2.1

theorem hNat_upper (z k : ℕ) (hz : z < 112) (hk : k ≤ 720) : hNat z k ≤ 100000000 := by
  have h := allIdx_spec _ wPackList 0 chkJBounds_eq k (by rw [wPackList_length]; omega)
  have h2 := allIdx_spec _ hPackList 0 h z (by rw [hPackList_length]; omega)
  simp only [Nat.zero_add, Bool.and_eq_true] at h2
  rw [hNat_eq_hExt z k hz hk]
  exact Nat.le_of_ble_eq_true h2.2

/-- The heights stored in `witness.json` agree with the sums of the first ten multipliers. -/
theorem hNat_eq_json (z k : ℕ) (hz : z < 112) (hk : k ≤ 720) :
    hNat z k = (hPackList.getD z 0 >>> (32 * k)) % 4294967296 := by
  rw [hNat_eq_hExt z k hz hk, hExt_eq]

/-- The statement of `tab_getD` (`NumKernelSound.lean`), proved here directly, so that the
facts below about the tables `wTab`, `hTab` do not depend on the kernel soundness module. -/
private theorem tab_getD_local {α : Type} (n : ℕ) (f : ℕ → α) (i : ℕ) (d : α) (h : i < n) :
    (tab n f).getD i d = f i := by
  unfold tab
  simp [Array.getD, h]

theorem wQ_cast (k z a : ℕ) (hk : k ≤ 720) (hz : z < 112) (ha : a < 17) :
    ((wQ k z a : ℚ) : ℝ) = (wNat k z a : ℝ) / 100000000 := by
  have hi : (k * 112 + z) * 17 + a < 721 * 112 * 17 := by omega
  have h1 : ((k * 112 + z) * 17 + a) / 1904 = k := by omega
  have h2 : ((k * 112 + z) * 17 + a) % 1904 / 17 = z := by omega
  have h3 : ((k * 112 + z) * 17 + a) % 17 = a := by omega
  unfold wQ wTab
  rw [tab_getD_local _ _ _ _ hi, h1, h2, h3, Rat.mkRat_eq_div, Rat.cast_div, Rat.cast_intCast,
    Int.cast_natCast, Rat.cast_natCast, Nat.cast_ofNat]

theorem wQ_nonneg (k z a : ℕ) : 0 ≤ wQ k z a := by
  unfold wQ
  exact Rat.mkRat_nonneg (Int.natCast_nonneg _) _

theorem hQ_cast (z k : ℕ) (hz : z < 112) (hk : k ≤ 720) : ((hQ z k : ℚ) : ℝ) = hR z k := by
  have hi : z * 721 + k < 112 * 721 := by omega
  have h1 : (z * 721 + k) / 721 = z := by omega
  have h2 : (z * 721 + k) % 721 = k := by omega
  unfold hQ hTab hR
  rw [tab_getD_local _ _ _ _ hi, h1, h2, Rat.mkRat_eq_div, Rat.cast_div, Rat.cast_intCast,
    Int.cast_natCast, Rat.cast_natCast, Nat.cast_ofNat]

theorem hR_mono (z k : ℕ) (hz : z < 112) (hk : k < 720) : hR z k ≤ hR z (k + 1) := by
  unfold hR
  have := hNat_mono z k hz hk
  gcongr

theorem hR_lower (z k : ℕ) (hz : z < 112) (hk : k ≤ 720) : 1 / 500 ≤ hR z k := by
  unfold hR
  have : (200000 : ℝ) ≤ hNat z k := by exact_mod_cast hNat_lower z k hz hk
  rw [le_div_iff₀ (by norm_num)]
  linarith

theorem hR_upper (z k : ℕ) (hz : z < 112) (hk : k ≤ 720) : hR z k ≤ 1 := by
  unfold hR
  have : (hNat z k : ℝ) ≤ 100000000 := by exact_mod_cast hNat_upper z k hz hk
  rw [div_le_iff₀ (by norm_num)]
  linarith

/-! ### The witness -/

/-- **The witness of the paper** (Subsection 6.1, Section 7.1), built from the generated data. -/
noncomputable def paperWitness : Witness where
  ς := fun z => (bandNat z : ℝ) / 20000
  ς_zero := by
    show (bandNat 0 : ℝ) / 20000 = 0
    rw [bandNat_zero]
    norm_num
  ς_last := by
    show (bandNat 112 : ℝ) / 20000 = 1
    rw [bandNat_last]
    norm_num
  ς_strictMono := by
    refine Fin.strictMono_iff_lt_succ.2 fun i => ?_
    show (bandNat (i.castSucc : ℕ) : ℝ) / 20000 < (bandNat (i.succ : ℕ) : ℝ) / 20000
    rw [Fin.val_castSucc, Fin.val_succ]
    have := bandNat_lt i i.isLt
    gcongr
  h := fun z => pwAff (hR z)
  h_affine := by
    intro z l x h0 h1
    show pwAff (hR z) x = (1 - (720 * x - (l : ℝ))) * pwAff (hR z) ((l : ℝ) / 720) +
      (720 * x - (l : ℝ)) * pwAff (hR z) (((l : ℝ) + 1) / 720)
    have hl1 : ((l : ℕ) : ℝ) + 1 = (((l : ℕ) + 1 : ℕ) : ℝ) := by push_cast; ring
    rw [pwAff_seg _ l.isLt h0 h1, pwAff_knot _ l.isLt.le, hl1, pwAff_knot _ l.isLt]
  h_mono := fun z => pwAff_monotoneOn _ fun k hk => hR_mono z k z.isLt hk
  h_lower := fun z _ hx => le_pwAff _ (fun k hk => hR_lower z k z.isLt hk) hx
  h_upper := fun z _ hx => pwAff_le _ (fun k hk => hR_upper z k z.isLt hk) hx
  w := fun z k a => (wNat k z a : ℝ) / 100000000
  m := fun z k a => (wNat k z (10 + a) : ℝ) / 100000000
  w_nonneg := fun _ _ _ => by positivity
  m_nonneg := fun _ _ _ => by positivity
  w_sum := by
    intro z k
    show ∑ a : Fin 10, (wNat k z a : ℝ) / 100000000 = pwAff (hR z) ((k : ℝ) / 720)
    rw [pwAff_knot _ (Nat.lt_succ_iff.1 k.isLt), ← Finset.sum_div, ← Nat.cast_sum,
      Fin.sum_univ_eq_sum_range (fun a => wNat k z a) 10]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, hR, hNat]

theorem paperWitness_ς (z : Fin 113) : paperWitness.ς z = (bandNat z : ℝ) / 20000 := rfl

theorem paperWitness_h (z : Fin 112) (x : ℝ) : paperWitness.h z x = pwAff (hR z) x := rfl

theorem paperWitness_h_knot (z : Fin 112) {k : ℕ} (hk : k ≤ 720) :
    paperWitness.h z ((k : ℝ) / 720) = hR z k := pwAff_knot _ hk

theorem paperWitness_w (z : Fin 112) (k : Fin 721) (a : Fin 10) :
    paperWitness.w z k a = (wNat k z a : ℝ) / 100000000 := rfl

theorem paperWitness_m (z : Fin 112) (k : Fin 721) (a : Fin 7) :
    paperWitness.m z k a = (wNat k z (10 + a) : ℝ) / 100000000 := rfl

end ColoringTriangleFree.Num
