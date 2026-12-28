import Proofs.EstMSampler
import Proofs.EstMSchedule

/-!
# Est: one batch of the estimator, computed on lists

The target `Setup.oneBatch` (`Targets/Estimator.lean`) multiplies `z₀` by, for every remaining
site `v` in increasing order, the product over the `k` stages `j` of `meanRatio v j`: the mean of
`J` ratios of site sums at samples, each sample being `stepsPerSample` steps of `Setup.step`
(factors `schedule v j`) from the all-blank state.  Here the same draws are written on a machine
input `a : MData = CData × Word`, with states `List ℕ`, the sampler context `cCtx a.1 v j`
(the context `ctxOf s (s.schedule v j)` of `Proofs/EstMSampler.lean`, computed from the parsed
data) and the guarded unary loop counts `gSteps`, `gJ`, `gK` of `Proofs/EstMParams.lean`:

* `cCtx_spec`: on `cdata s` the computed context is `ctxOf s (s.schedule v j)`;
* `mSample_run`, `mMeanRatio_run`, `mOneBatch_run`: on the input
  `(cdata s, Word.unary ⌈1/η⌉₊)` of a valid setup with unit errors, every coin word gives the
  target's result (states as `List.ofFn`) and leaves the same remaining coins, so the coins are
  read in the same order;
* `mSample_ptd`, `mMeanRatio_ptd`, `mOneBatch_ptd`: the three draws are polynomial-time families
  (`PTD`) on all inputs.

The size bounds behind the `PTD` statements: every successful sample has the length of the
all-blank state and entries among the blanks and labels (`mb_sample_shape`, from
`ms_step_shape`); ratios, means and products are values of polynomial-time functions at
arguments of polynomial size, and the loops run at most `mp_bound a` times.
-/

set_option autoImplicit false
noncomputable section
open scoped Classical
namespace Forest.Est
open Forest Forest.Estimator Forest.BitLib

/-! ## The draws -/

/-- The sampler context of stage `j` of site `v`, computed from the parsed data. -/
def cCtx (d : CData) (v j : ℕ) : Ctx :=
  ((cActive d, cLists d, cRem d), (cLabels d, (cNames d).getLast?.getD 0, cBlankWeight d, cR d),
    cGammaTable d v j)

/-- The guarded loop counts. -/
def gSteps (a : MData) : ℕ := (Word.unary (min (cSteps a.1) (mp_bound a))).len
def gJ (a : MData) : ℕ := (Word.unary (min (cJ a.1) (mp_bound a))).len
def gK (a : MData) : ℕ := (Word.unary (min (cK a.1) (mp_bound a))).len

/-- The concrete `sample`. -/
def mSample (a : MData) (v j : ℕ) : Draw (List ℕ) :=
  (List.range (gSteps a)).foldlM (fun x _ => cStep (cCtx a.1 v j) x) (cBlankState a.1)

/-- The concrete `meanRatio`. -/
def mMeanRatio (a : MData) (v j : ℕ) : Draw ℚ := do
  let ys ← (List.range (gJ a)).mapM fun _ => do
    let x ← mSample a v j
    return cSiteSum a.1 v (j+1) x / cSiteSum a.1 v j x
  return ys.sum / (gJ a : ℚ)

/-- The concrete `oneBatch`. -/
def mOneBatch (a : MData) : Draw ℚ := do
  let bySite ← (cRem a.1).mapM fun v => do
    let byStage ← (List.range (gK a)).mapM (mMeanRatio a v)
    return byStage.prod
  return cZ0 a.1 * bySite.prod

/-- One ratio of `mMeanRatio`. -/
def mb_ratio (a : MData) (v j : ℕ) : Draw ℚ :=
  mSample a v j >>= fun x => pure (cSiteSum a.1 v (j+1) x / cSiteSum a.1 v j x)

theorem mb_meanRatio_def (a : MData) (v j : ℕ) : mMeanRatio a v j =
    ((List.range (gJ a)).mapM fun _ => mb_ratio a v j) >>= fun ys =>
      pure (ys.sum / (gJ a : ℚ)) := rfl

/-- The stage product of one site. -/
def mb_site (a : MData) (v : ℕ) : Draw ℚ :=
  (List.range (gK a)).mapM (mMeanRatio a v) >>= fun byStage => pure byStage.prod

theorem mb_oneBatch_def (a : MData) : mOneBatch a =
    (cRem a.1).mapM (mb_site a) >>= fun bySite => pure (cZ0 a.1 * bySite.prod) := rfl

theorem mb_labels_cCtx (d : CData) (v j : ℕ) : ms_labels (cCtx d v j) = cLabels d := rfl

/-! ## The context -/

theorem cCtx_spec {s : Estimator.Setup} (hvalid : s.g.valid) (hη0 : 0 < s.η) (hη1 : s.η < 1)
    (v : Fin s.g.n) (j : ℕ) : cCtx (cdata s) v.val j = ctxOf s (s.schedule v j) := by
  unfold cCtx ctxOf
  rw [cRem_spec hvalid hη0 hη1, cLabels_spec hvalid hη0 hη1, sc_top_spec, cBlankWeight_spec,
    cR_spec hvalid hη0 hη1, cGammaTable_spec]
  rfl

/-! ## Refinement -/

/-- A monadic fold of a step refining a target step refines the target fold. -/
theorem mb_foldlM_run {β σ σ' : Type} (φ : σ → σ') (f : σ → β → Draw σ) (g : σ' → β → Draw σ')
    (h : ∀ x b w, (g (φ x) b).run w = ((f x b).run w).map (fun p => (φ p.1, p.2))) :
    ∀ (L : List β) (x : σ) (w : Bit.Bits),
      (L.foldlM g (φ x)).run w = ((L.foldlM f x).run w).map (fun p => (φ p.1, p.2)) := by
  intro L
  induction L with
  | nil => intro x w; rfl
  | cons b L ih =>
    intro x w
    rw [List.foldlM_cons, List.foldlM_cons, dp_bind_run, dp_bind_run, h]
    cases (f x b).run w with
    | none => rfl
    | some q => exact ih q.1 q.2

section Run
variable (s : Estimator.Setup) (hvalid : s.g.valid) (hη : unitError s.η) (hδ : unitError s.δ)
include hvalid hη hδ

theorem mSample_run (v : Fin s.g.n) (j : ℕ) (w : Bit.Bits) :
    (mSample (cdata s, Word.unary ⌈1 / s.η⌉₊) v.val j).run w
      = ((s.sample v j).run w).map (fun p => (List.ofFn p.1, p.2)) := by
  have hn : gSteps (cdata s, Word.unary ⌈1 / s.η⌉₊) = s.stepsPerSample := by
    unfold gSteps
    rw [mp_cSteps_unary_eq hvalid hη hδ, Word.len_unary]
  have hc : cCtx (cdata s) v.val j = ctxOf s (s.schedule v j) := cCtx_spec hvalid hη.1 hη.2 v j
  unfold mSample Estimator.Setup.sample
  rw [hn]
  show (List.foldlM (fun x _ => cStep (cCtx (cdata s) v.val j) x) (cBlankState (cdata s))
    (List.range s.stepsPerSample)).run w = _
  rw [hc, cBlankState_spec]
  exact mb_foldlM_run List.ofFn _ _ (fun x _ w => cStep_run s (s.schedule v j) x w) _ _ _

theorem mb_ratio_eq (v : Fin s.g.n) (j : ℕ) :
    mb_ratio (cdata s, Word.unary ⌈1 / s.η⌉₊) v.val j =
      (s.sample v j >>= fun x => pure (s.siteSum v (j+1) x / s.siteSum v j x)) := by
  apply StateT.ext
  intro w
  unfold mb_ratio
  rw [dp_bind_run, dp_bind_run, mSample_run s hvalid hη hδ v j w]
  cases (s.sample v j).run w with
  | none => rfl
  | some q =>
    show some (cSiteSum (cdata s) v.val (j+1) (List.ofFn q.1) /
      cSiteSum (cdata s) v.val j (List.ofFn q.1), q.2) =
      some (s.siteSum v (j+1) q.1 / s.siteSum v j q.1, q.2)
    rw [cSiteSum_spec hvalid hη.1 hη.2, cSiteSum_spec hvalid hη.1 hη.2]

theorem mb_meanRatio_eq (v : Fin s.g.n) (j : ℕ) :
    mMeanRatio (cdata s, Word.unary ⌈1 / s.η⌉₊) v.val j = s.meanRatio v j := by
  have hJ : gJ (cdata s, Word.unary ⌈1 / s.η⌉₊) = s.J := by
    unfold gJ
    rw [mp_cJ_unary_eq hvalid hη hδ, Word.len_unary]
  rw [mb_meanRatio_def, hJ, mb_ratio_eq s hvalid hη hδ v j]
  rfl

theorem mMeanRatio_run (v : Fin s.g.n) (j : ℕ) (w : Bit.Bits) :
    (mMeanRatio (cdata s, Word.unary ⌈1 / s.η⌉₊) v.val j).run w = (s.meanRatio v j).run w := by
  rw [mb_meanRatio_eq s hvalid hη hδ v j]

theorem mb_oneBatch_eq : mOneBatch (cdata s, Word.unary ⌈1 / s.η⌉₊) = s.oneBatch := by
  have hK : gK (cdata s, Word.unary ⌈1 / s.η⌉₊) = s.k := by
    unfold gK
    rw [mp_cK_unary_eq hvalid hη hδ, Word.len_unary]
  have hsite : mb_site (cdata s, Word.unary ⌈1 / s.η⌉₊) ∘ Fin.val = fun v : Fin s.g.n =>
      (List.range s.k).mapM (s.meanRatio v) >>= fun byStage => pure byStage.prod := by
    funext v
    show (List.range (gK (cdata s, Word.unary ⌈1 / s.η⌉₊))).mapM
      (mMeanRatio (cdata s, Word.unary ⌈1 / s.η⌉₊) v.val) >>= _ = _
    rw [hK, show mMeanRatio (cdata s, Word.unary ⌈1 / s.η⌉₊) v.val = s.meanRatio v from
      funext fun j => mb_meanRatio_eq s hvalid hη hδ v j]
  rw [mb_oneBatch_def]
  show (cRem (cdata s)).mapM _ >>= (fun bySite => pure (cZ0 (cdata s) * bySite.prod)) = _
  rw [cRem_spec hvalid hη.1 hη.2, cZ0_spec hvalid hη.1 hη.2]
  unfold vlist
  rw [List.mapM_map, hsite]
  rfl

theorem mOneBatch_run (w : Bit.Bits) :
    (mOneBatch (cdata s, Word.unary ⌈1 / s.η⌉₊)).run w = s.oneBatch.run w := by
  rw [mb_oneBatch_eq s hvalid hη hδ]

end Run

/-! ## Size bounds -/

/-- A polynomial-time function of a polynomially small argument is polynomially small. -/
theorem mb_out {γ δ : Type} [Code γ] [Code δ] {g : γ → δ} (hg : PT g) (B : Bit.Budget) :
    ∃ C : Bit.Budget, ∀ (n : ℕ) (y : γ), size y ≤ B.atSize n → size (g y) ≤ C.atSize n := by
  obtain ⟨G, hG⟩ := hg.size_le
  obtain ⟨C, hC⟩ := Budget.exists_comp G B
  exact ⟨C, fun n y hy => (hG y).trans ((Budget.atSize_mono G hy).trans (hC n))⟩

theorem mb_pair {γ δ : Type} [Code γ] [Code δ] (A B : Bit.Budget) :
    ∃ C : Bit.Budget, ∀ (n : ℕ) (x : γ) (y : δ), size x ≤ A.atSize n → size y ≤ B.atSize n →
      size (x, y) ≤ C.atSize n := by
  obtain ⟨C, hC⟩ := (((PB.const 2).mul (PB.budget A)).add (PB.budget B)).add (PB.const 1)
    (sz := fun n : ℕ => n)
  refine ⟨C, fun n x y hx hy => ?_⟩
  have h := hC n
  simp only at h
  rw [size_pair x y]
  omega

theorem mb_list {γ : Type} [Code γ] (L K : Bit.Budget) :
    ∃ C : Bit.Budget, ∀ (n : ℕ) (l : List γ), l.length ≤ L.atSize n →
      (∀ y ∈ l, size y ≤ K.atSize n) → size l ≤ C.atSize n := by
  obtain ⟨C, hC⟩ := ((PB.budget (sz := fun n : ℕ => n) L).mul
    (((PB.const 2).mul (PB.budget K)).add (PB.const 3))).add (PB.const 1)
  refine ⟨C, fun n l hl hy => ?_⟩
  have h1 := dp_size_list_le (K.atSize n) l hy
  have h2 := hC n
  simp only at h2
  have h3 := Nat.mul_le_mul_right (2 * K.atSize n + 3) hl
  omega

theorem mb_self : ∃ I : Bit.Budget, ∀ n : ℕ, n ≤ I.atSize n := PB.self (sz := fun n : ℕ => n)

theorem mb_size_nat_le {m M : ℕ} (h : m ≤ M) : size m ≤ 2 * M + 1 := by
  have h1 := size_nat_mono h
  have h2 := natSize_le_self M
  rw [size_nat M] at h1
  omega

/-! ## Shape of the samples -/

/-- The shape of a sample: the length of the all-blank state, entries among the blanks and the
labels. -/
def mb_P (d : CData) (x : List ℕ) : Prop :=
  x.length = (cBlankState d).length ∧ ∀ y ∈ x, y ∈ cBlankState d ∨ y ∈ cLabels d

theorem mb_P_step (d : CData) (v j : ℕ) (x : List ℕ) (w : Bit.Bits) (x' : List ℕ)
    (w' : Bit.Bits) (hx : mb_P d x) (h : (cStep (cCtx d v j) x).run w = some (x', w')) :
    mb_P d x' := by
  obtain ⟨h1, h2⟩ := ms_step_shape _ x w x' w' h
  refine ⟨h1.trans hx.1, fun y hy => ?_⟩
  rcases h2 y hy with h | h
  · exact hx.2 y h
  · exact Or.inr h

theorem mb_fold_shape (d : CData) (v j : ℕ) : ∀ (L x : List ℕ) (w : Bit.Bits) (x' : List ℕ)
    (w' : Bit.Bits), mb_P d x →
    (L.foldlM (fun x _ => cStep (cCtx d v j) x) x).run w = some (x', w') → mb_P d x' := by
  intro L
  induction L with
  | nil =>
    intro x w x' w' hx h
    have h' : (some (x, w) : Option (List ℕ × Bit.Bits)) = some (x', w') := h
    cases h'
    exact hx
  | cons b L ih =>
    intro x w x' w' hx h
    rw [List.foldlM_cons] at h
    obtain ⟨x1, w1, h1, h2⟩ := dp_bind_some h
    exact ih x1 w1 x' w' (mb_P_step d v j x w x1 w1 hx h1) h2

theorem mb_sample_shape (a : MData) (v j : ℕ) (w : Bit.Bits) (x : List ℕ) (w' : Bit.Bits)
    (h : (mSample a v j).run w = some (x, w')) : mb_P a.1 x :=
  mb_fold_shape a.1 v j _ _ w x w' ⟨rfl, fun _ hy => Or.inl hy⟩ h

/-- Lists of the shape of a sample are polynomially small. -/
theorem mb_P_bound {α : Type} [Code α] {f : α → CData} (hf : PT f) :
    ∃ B : Bit.Budget, ∀ (a : α) (x : List ℕ), mb_P (f a) x → size x ≤ B.atSize (size a) := by
  have hT : PT (fun a => cBlankState (f a) ++ cLabels (f a)) :=
    PT.append (sc_cBlankState_comp hf) (sc_cLabels_comp hf)
  obtain ⟨T, hT'⟩ := hT.size_le
  obtain ⟨C, hC⟩ := mb_list (γ := ℕ) T T
  refine ⟨C, fun a x hx => hC (size a) x ?_ ?_⟩
  · have h1 := length_le_size (cBlankState (f a) ++ cLabels (f a))
    have h2 := hT' a
    simp only at h2
    rw [List.length_append] at h1
    rw [hx.1]
    omega
  · intro y hy
    have hm : y ∈ cBlankState (f a) ++ cLabels (f a) := List.mem_append.mpr (hx.2 y hy)
    have h1 := size_elem_le hm
    have h2 := hT' a
    simp only at h2
    omega

/-- Runs of `mapM`: one output per input, each an output of the body on some input. -/
theorem mb_mapM_shape {β γ : Type} (f : β → Draw γ) : ∀ (xs : List β) (w : Bit.Bits)
    (ys : List γ) (w' : Bit.Bits), (xs.mapM f).run w = some (ys, w') →
    ys.length = xs.length ∧ ∀ y ∈ ys, ∃ x ∈ xs, ∃ w1 w2, (f x).run w1 = some (y, w2) := by
  intro xs
  induction xs with
  | nil =>
    intro w ys w' h
    have h' : (some ([], w) : Option (List γ × Bit.Bits)) = some (ys, w') := h
    cases h'
    simp
  | cons x xs ih =>
    intro w ys w' h
    rw [List.mapM_cons] at h
    obtain ⟨y, w1, h1, h2⟩ := dp_bind_some h
    obtain ⟨zs, w2, h3, h4⟩ := dp_bind_some h2
    obtain ⟨hl, hz⟩ := ih w1 zs w2 h3
    have h4' : (some (y :: zs, w2) : Option (List γ × Bit.Bits)) = some (ys, w') := h4
    cases h4'
    refine ⟨by simp [hl], fun u hu => ?_⟩
    rcases List.mem_cons.mp hu with rfl | hu
    · exact ⟨x, List.mem_cons_self, w, w1, h1⟩
    · obtain ⟨b, hb, w3, w4, hr⟩ := hz u hu
      exact ⟨b, List.mem_cons_of_mem _ hb, w3, w4, hr⟩

/-! ## Polynomial time -/

theorem mb_cCtx_comp {α : Type*} [Code α] {f : α → CData} {v j : α → ℕ} (h : PT f) (hv : PT v)
    (hj : PT j) : PT (fun a => cCtx (f a) (v a) (j a)) :=
  PT.prodMk (PT.prodMk (mg_cActive_comp h) (PT.prodMk (mg_cLists_comp h) (sc_cRem_comp h)))
    (PT.prodMk (PT.prodMk (sc_cLabels_comp h)
      (PT.prodMk (PT.getD (PT.getLast? (mc_cNames_comp h)) (PT.const 0))
        (PT.prodMk (mp_cBlankWeight_comp h) (mp_cR_comp h))))
      (sc_cGammaTable_comp h hv hj))

theorem mSample_ptd : PTD (fun p : MData × ℕ × ℕ => mSample p.1 p.2.1 p.2.2) := by
  have hxs : PT (fun p : MData × ℕ × ℕ => List.range (gSteps p.1)) :=
    PT.range_len (cSteps_unary_pt.comp (PT.fst PT.id))
  have h0 : PT (fun p : MData × ℕ × ℕ => cBlankState p.1.1) :=
    sc_cBlankState_comp (PT.fst (PT.fst PT.id))
  have hq : PT (fun q : (MData × ℕ × ℕ) × List ℕ × ℕ =>
      ((cCtx q.1.1.1 q.1.2.1 q.1.2.2, q.2.1) : Ctx × List ℕ)) :=
    PT.prodMk (mb_cCtx_comp (PT.fst (PT.fst (PT.fst PT.id))) (PT.fst (PT.snd (PT.fst PT.id)))
      (PT.snd (PT.snd (PT.fst PT.id)))) (PT.fst (PT.snd PT.id))
  have hf : PTD (fun q : (MData × ℕ × ℕ) × List ℕ × ℕ =>
      cStep (cCtx q.1.1.1 q.1.2.1 q.1.2.2) q.2.1) :=
    (dp_comp (d := fun c : Ctx × List ℕ => cStep c.1 c.2) cStep_ptd hq).congr fun _ _ => rfl
  obtain ⟨B, hB⟩ := mb_P_bound (f := fun p : MData × ℕ × ℕ => p.1.1) (PT.fst (PT.fst PT.id))
  have hP0 : ∀ p : MData × ℕ × ℕ, mb_P p.1.1 (cBlankState p.1.1) :=
    fun _ => ⟨rfl, fun _ hy => Or.inl hy⟩
  have hP : ∀ (p : MData × ℕ × ℕ) (x : List ℕ) (b : ℕ) (w : Bit.Bits) (x' : List ℕ)
      (w' : Bit.Bits), b ∈ List.range (gSteps p.1) → mb_P p.1.1 x →
      (cStep (cCtx p.1.1 p.2.1 p.2.2) x).run w = some (x', w') → mb_P p.1.1 x' :=
    fun p x _ w x' w' _ hx h => mb_P_step p.1.1 p.2.1 p.2.2 x w x' w' hx h
  have hB' : ∀ (p : MData × ℕ × ℕ) (x : List ℕ), mb_P p.1.1 x → size x ≤ B.atSize (size p) := hB
  have hfold := PTD.foldlM (xs := fun p : MData × ℕ × ℕ => List.range (gSteps p.1))
    (s₀ := fun p : MData × ℕ × ℕ => cBlankState p.1.1)
    (f := fun (p : MData × ℕ × ℕ) (x : List ℕ) (_ : ℕ) => cStep (cCtx p.1.1 p.2.1 p.2.2) x)
    hxs h0 hf (fun p x => mb_P p.1.1 x) hP0 hP ⟨B, hB'⟩
  exact hfold

/-- The ratio of one sample. -/
def mb_R (q : (MData × ℕ × ℕ) × List ℕ) : ℚ :=
  cSiteSum q.1.1.1 q.1.2.1 (q.1.2.2 + 1) q.2 / cSiteSum q.1.1.1 q.1.2.1 q.1.2.2 q.2

theorem mb_R_pt : PT mb_R := by
  have f1 : PT (fun q : (MData × ℕ × ℕ) × List ℕ => q.1.1.1) := PT.fst (PT.fst (PT.fst PT.id))
  have v1 : PT (fun q : (MData × ℕ × ℕ) × List ℕ => q.1.2.1) := PT.fst (PT.snd (PT.fst PT.id))
  have j1 : PT (fun q : (MData × ℕ × ℕ) × List ℕ => q.1.2.2) := PT.snd (PT.snd (PT.fst PT.id))
  have x1 : PT (fun q : (MData × ℕ × ℕ) × List ℕ => q.2) := PT.snd PT.id
  exact PT.rat_div (sc_cSiteSum_comp f1 v1 (PT.add j1 (PT.const 1)) x1)
    (sc_cSiteSum_comp f1 v1 j1 x1)

theorem mb_ratio_ptd : PTD (fun p : MData × ℕ × ℕ => mb_ratio p.1 p.2.1 p.2.2) :=
  (PTD.bind (d := fun p : MData × ℕ × ℕ => mSample p.1 p.2.1 p.2.2)
    (f := fun (p : MData × ℕ × ℕ) (x : List ℕ) => (pure (mb_R (p, x)) : Draw ℚ)) mSample_ptd
    (PTD.pure (g := mb_R) mb_R_pt)).congr fun _ _ => rfl

theorem mb_ratio_bound : ∃ B : Bit.Budget, ∀ (p : MData × ℕ × ℕ) (w : Bit.Bits) (c : ℚ)
    (w' : Bit.Bits), (mb_ratio p.1 p.2.1 p.2.2).run w = some (c, w') →
      size c ≤ B.atSize (size p) := by
  obtain ⟨BX, hBX⟩ := mb_P_bound (f := fun p : MData × ℕ × ℕ => p.1.1) (PT.fst (PT.fst PT.id))
  obtain ⟨I, hI⟩ := mb_self
  obtain ⟨BP, hBP⟩ := mb_pair (γ := MData × ℕ × ℕ) (δ := List ℕ) I BX
  obtain ⟨C, hC⟩ := mb_out mb_R_pt BP
  refine ⟨C, fun p w c w' h => ?_⟩
  obtain ⟨x, w1, h1, h2⟩ := dp_bind_some h
  have hc : c = mb_R (p, x) := (Prod.mk.inj (Option.some.inj h2)).1.symm
  rw [hc]
  exact hC (size p) (p, x) (hBP (size p) p x (hI _) (hBX p x (mb_sample_shape _ _ _ w x w1 h1)))

/-- The final quotient of `mMeanRatio`. -/
def mb_F (q : (MData × ℕ × ℕ) × List ℚ) : ℚ := q.2.sum / (gJ q.1.1 : ℚ)

theorem mb_F_pt : PT mb_F :=
  PT.rat_div (PT.ratSum (PT.snd PT.id))
    (PT.natCast_rat (PT.len (cJ_unary_pt.comp (PT.fst (PT.fst PT.id)))))

theorem mMeanRatio_ptd : PTD (fun p : MData × ℕ × ℕ => mMeanRatio p.1 p.2.1 p.2.2) := by
  have hxs : PT (fun p : MData × ℕ × ℕ => List.range (gJ p.1)) :=
    PT.range_len (cJ_unary_pt.comp (PT.fst PT.id))
  have hf : PTD (fun q : (MData × ℕ × ℕ) × ℕ => mb_ratio q.1.1 q.1.2.1 q.1.2.2) :=
    dp_comp (d := fun p : MData × ℕ × ℕ => mb_ratio p.1 p.2.1 p.2.2)
      (h := fun q : (MData × ℕ × ℕ) × ℕ => q.1) mb_ratio_ptd (PT.fst PT.id)
  obtain ⟨B, hB⟩ := mb_ratio_bound
  have hm := PTD.mapM (xs := fun p : MData × ℕ × ℕ => List.range (gJ p.1))
    (f := fun (p : MData × ℕ × ℕ) (_ : ℕ) => mb_ratio p.1 p.2.1 p.2.2) hxs hf
    ⟨B, fun p _ _ w c w' h => hB p w c w' h⟩
  exact (PTD.bind (f := fun (p : MData × ℕ × ℕ) (ys : List ℚ) => (pure (mb_F (p, ys)) : Draw ℚ)) hm
    (PTD.pure (g := mb_F) mb_F_pt)).congr fun _ _ => rfl

theorem mb_meanRatio_bound : ∃ B : Bit.Budget, ∀ (p : MData × ℕ × ℕ) (w : Bit.Bits) (c : ℚ)
    (w' : Bit.Bits), (mMeanRatio p.1 p.2.1 p.2.2).run w = some (c, w') →
      size c ≤ B.atSize (size p) := by
  obtain ⟨B1, hB1⟩ := mb_ratio_bound
  obtain ⟨BJ, hBJ⟩ := (cJ_unary_pt.comp (PT.fst PT.id) :
    PT (fun p : MData × ℕ × ℕ => Word.unary (min (cJ p.1.1) (mp_bound p.1)))).size_le
  obtain ⟨BY, hBY⟩ := mb_list (γ := ℚ) BJ B1
  obtain ⟨I, hI⟩ := mb_self
  obtain ⟨BP, hBP⟩ := mb_pair (γ := MData × ℕ × ℕ) (δ := List ℚ) I BY
  obtain ⟨C, hC⟩ := mb_out mb_F_pt BP
  refine ⟨C, fun p w c w' h => ?_⟩
  rw [mb_meanRatio_def] at h
  obtain ⟨ys, w1, h1, h2⟩ := dp_bind_some h
  have hc : c = mb_F (p, ys) := (Prod.mk.inj (Option.some.inj h2)).1.symm
  rw [hc]
  obtain ⟨hl, hy⟩ := mb_mapM_shape _ _ w ys w1 h1
  have hJ : gJ p.1 ≤ BJ.atSize (size p) := hBJ p
  have hsy : size ys ≤ BY.atSize (size p) := by
    refine hBY (size p) ys ?_ fun y hy' => ?_
    · rw [hl, List.length_range]
      exact hJ
    · obtain ⟨_, _, w2, w3, hr⟩ := hy y hy'
      exact hB1 p w2 y w3 hr
  exact hC (size p) (p, ys) (hBP (size p) p ys (hI _) hsy)

theorem mb_stage_bound : ∃ B : Bit.Budget, ∀ (q : MData × ℕ) (j : ℕ), j ∈ List.range (gK q.1) →
    ∀ (w : Bit.Bits) (c : ℚ) (w' : Bit.Bits), (mMeanRatio q.1 q.2 j).run w = some (c, w') →
      size c ≤ B.atSize (size q) := by
  obtain ⟨BM, hBM⟩ := mb_meanRatio_bound
  obtain ⟨BK, hBK⟩ := (cK_unary_pt.comp (PT.fst PT.id) :
    PT (fun q : MData × ℕ => Word.unary (min (cK q.1.1) (mp_bound q.1)))).size_le
  obtain ⟨C, hC⟩ := PB.atSize BM ((((PB.const 2).mul PB.self).add
    ((PB.const 2).mul (PB.budget BK))).add (PB.const 3)) (sz := fun n : ℕ => n)
  refine ⟨C, fun q j hj w c w' h => ?_⟩
  have h1 := hBM (q.1, q.2, j) w c w' h
  have h2 : j < gK q.1 := List.mem_range.mp hj
  have h3 : gK q.1 ≤ BK.atSize (size q) := hBK q
  have h4 : size j ≤ 2 * gK q.1 + 1 := mb_size_nat_le h2.le
  have h5 : size ((q.1, q.2, j) : MData × ℕ × ℕ) ≤ 2 * size q + 2 * BK.atSize (size q) + 3 := by
    have hq := size_prod q
    rw [size_pair q.1 (q.2, j), size_pair q.2 j]
    omega
  have h6 := hC (size q)
  simp only at h6
  exact h1.trans ((Budget.atSize_mono BM h5).trans h6)

theorem mb_site_ptd : PTD (fun q : MData × ℕ => mb_site q.1 q.2) := by
  have hxs : PT (fun q : MData × ℕ => List.range (gK q.1)) :=
    PT.range_len (cK_unary_pt.comp (PT.fst PT.id))
  have hf : PTD (fun r : (MData × ℕ) × ℕ => mMeanRatio r.1.1 r.1.2 r.2) :=
    dp_comp (d := fun p : MData × ℕ × ℕ => mMeanRatio p.1 p.2.1 p.2.2)
      (h := fun r : (MData × ℕ) × ℕ => (r.1.1, r.1.2, r.2)) mMeanRatio_ptd
      (PT.prodMk (PT.fst (PT.fst PT.id)) (PT.prodMk (PT.snd (PT.fst PT.id)) (PT.snd PT.id)))
  obtain ⟨B, hB⟩ := mb_stage_bound
  have hm := PTD.mapM (xs := fun q : MData × ℕ => List.range (gK q.1))
    (f := fun (q : MData × ℕ) (j : ℕ) => mMeanRatio q.1 q.2 j) hxs hf
    ⟨B, fun q j hj w c w' h => hB q j hj w c w' h⟩
  exact (PTD.bind (f := fun (_ : MData × ℕ) (bs : List ℚ) => (pure bs.prod : Draw ℚ)) hm
    (PTD.pure (g := fun r : (MData × ℕ) × List ℚ => r.2.prod) (PT.ratProd (PT.snd PT.id)))).congr
    fun _ _ => rfl

theorem mb_site_bound : ∃ B : Bit.Budget, ∀ (a : MData) (v : ℕ), v ∈ cRem a.1 →
    ∀ (w : Bit.Bits) (c : ℚ) (w' : Bit.Bits), (mb_site a v).run w = some (c, w') →
      size c ≤ B.atSize (size a) := by
  obtain ⟨BS, hBS⟩ := mb_stage_bound
  obtain ⟨BR, hBR⟩ := (sc_cRem_comp (PT.fst PT.id) : PT (fun a : MData => cRem a.1)).size_le
  obtain ⟨BK, hBK⟩ := cK_unary_pt.size_le
  obtain ⟨C1, hC1⟩ := PB.atSize BS ((((PB.const 2).mul PB.self).add (PB.budget BR)).add
    (PB.const 1)) (sz := fun n : ℕ => n)
  obtain ⟨BY, hBY⟩ := mb_list (γ := ℚ) BK C1
  obtain ⟨C, hC⟩ := mb_out (PT.ratProd PT.id : PT (fun l : List ℚ => l.prod)) BY
  refine ⟨C, fun a v hv w c w' h => ?_⟩
  obtain ⟨bs, w1, h1, h2⟩ := dp_bind_some h
  have hc : c = bs.prod := (Prod.mk.inj (Option.some.inj h2)).1.symm
  rw [hc]
  obtain ⟨hl, hy⟩ := mb_mapM_shape _ _ w bs w1 h1
  have hv' : size v ≤ BR.atSize (size a) := by
    have e1 := size_elem_le hv
    have e2 := hBR a
    simp only at e2
    omega
  have hav : size (a, v) ≤ 2 * size a + BR.atSize (size a) + 1 := by
    rw [size_pair a v]
    omega
  have hC1a := hC1 (size a)
  simp only at hC1a
  have hK : gK a ≤ BK.atSize (size a) := hBK a
  refine hC (size a) bs (hBY (size a) bs ?_ ?_)
  · rw [hl, List.length_range]
    exact hK
  · intro y hy'
    obtain ⟨j, hj, w2, w3, hr⟩ := hy y hy'
    exact (hBS (a, v) j hj w2 y w3 hr).trans ((Budget.atSize_mono BS hav).trans hC1a)

theorem mOneBatch_ptd : PTD mOneBatch := by
  have hxs : PT (fun a : MData => cRem a.1) := sc_cRem_comp (PT.fst PT.id)
  obtain ⟨B, hB⟩ := mb_site_bound
  have hm := PTD.mapM (xs := fun a : MData => cRem a.1)
    (f := fun (a : MData) (v : ℕ) => mb_site a v) hxs mb_site_ptd
    ⟨B, fun a v hv w c w' h => hB a v hv w c w' h⟩
  have hfin : PT (fun q : MData × List ℚ => cZ0 q.1.1 * q.2.prod) :=
    PT.rat_mul (sc_cZ0_comp (PT.fst (PT.fst PT.id))) (PT.ratProd (PT.snd PT.id))
  exact (PTD.bind (f := fun (a : MData) (bySite : List ℚ) => (pure (cZ0 a.1 * bySite.prod) : Draw ℚ))
    hm
    (PTD.pure (g := fun q : MData × List ℚ => cZ0 q.1.1 * q.2.prod) hfin)).congr fun _ _ => rfl

end Forest.Est
