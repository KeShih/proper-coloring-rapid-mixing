import Proofs.EstMParams
import Proofs.EstMExit
import Proofs.EstMZero
import Proofs.EstDrawPT

/-! # Est: batch values, the median and the output on the bit machine

Fix a batch program `ob : MData → Draw ℚ` (`MData = CData × Word`, `Proofs/EstMParams.lean`).
On the machine input `a = (cdata s, Word.unary ⌈1/s.η⌉₊)` of a valid setup it should run as
`s.oneBatch`.  This file writes the last lines of `Targets/Estimator.lean` (`batchValue`,
`median`, `output`) on the machine data:

* `gCap`, `gBatches`, `gH`: the loop counts `cap`, `2·halfBatches+1`, `h` as lengths of the
  guarded unary words of `Proofs/EstMParams.lean` (so that they are polynomially bounded on
  every input);
* `mBatchValue`, `mMedian`, `mOutput`: the same formulas as `Setup.batchValue`,
  `Setup.median`, `Setup.output`, with the parameters computed from `a`.

Main results:

* `mOutput_eq`: on valid inputs, `mOutput ob a w = s.output w` whenever `ob` runs as
  `s.oneBatch`;
* `mOutput_pt`: `mOutput ob` is polynomial time whenever `ob` is (`PTD ob`);
* `machine_of_oneBatch`: one fixed program and budget report `s.output` on every tape of
  length `s.tapeLength`, in exactly the form of the hypothesis `hrun` of
  `estimator114_of_program` (`Proofs/EstMachine.lean`).

Elaboration note: `whnf` of `gCap a` and the other counts evaluates the parameters of
`Proofs/EstMParams.lean` and does not terminate in practice.  The `PT` proofs therefore give
the implicit functions of `PT.comp`, `PT.option_elim`, `PT.map` explicitly, clean projections
with `dsimp only`, and pass to the definitions through separate equations (`mo_bv_eq`,
`mo_median_eq`), so that unification never has to unfold a count.
-/

set_option autoImplicit false
noncomputable section
open scoped Classical
namespace Forest.Est
open Forest Forest.Estimator Forest.BitLib

/-! ## The definitions -/

/-- The cap on the coins of one batch, cut off at the guard. -/
def gCap (a : MData) : ℕ := (Word.unary (min (cCap a.1) (mp_bound a))).len
/-- The number `2·halfBatches+1` of batches, cut off at the guard. -/
def gBatches (a : MData) : ℕ := (Word.unary (min (2 * cHalf a.1 + 1) (mp_bound a))).len
/-- The number `h` of remaining vertices, cut off at the guard. -/
def gH (a : MData) : ℕ := (Word.unary (min (cH a.1 (cFailed a.1)) (mp_bound a))).len

/-- The value of one batch on the first `gCap a` coins (`1` if the coins run out). -/
def mBatchValue (ob : MData → Draw ℚ) (a : MData) (w : Bit.Bits) : ℚ :=
  match (ob a).run (w.take (gCap a)) with
  | none => 1
  | some (z, _) => z

/-- The median of the `gBatches a` batch values, batch `i` on the coins from `i · gCap a`. -/
def mMedian (ob : MData → Draw ℚ) (a : MData) (w : Bit.Bits) : ℚ :=
  let values := (List.range (gBatches a)).map fun i => mBatchValue ob a (w.drop (i * gCap a))
  ((values.mergeSort (fun x y => decide (x ≤ y)))[cHalf a.1]?).getD 1

/-- The output of the estimator, computed from the machine data. -/
def mOutput (ob : MData → Draw ℚ) (a : MData) (w : Bit.Bits) : ℚ :=
  if cZeroCase a.1 (cFailed a.1) then 0 else
    cCorrection a.1 (cFailed a.1) *
      (if gH a * cQ a.1 = 0 then cBlankWeight a.1 ^ gH a else mMedian ob a w)

/-! ## Agreement with the specification on valid inputs -/

section Valid
variable {s : Estimator.Setup} (hvalid : s.g.valid) (hη : unitError s.η) (hδ : unitError s.δ)
include hvalid hη hδ

theorem mo_gCap_eq : gCap (cdata s, Word.unary ⌈1 / s.η⌉₊) = s.cap := by
  unfold gCap
  rw [mp_cCap_unary_eq hvalid hη hδ, Word.len_unary]

theorem mo_gBatches_eq :
    gBatches (cdata s, Word.unary ⌈1 / s.η⌉₊) = 2 * s.halfBatches + 1 := by
  unfold gBatches
  rw [mp_cBatches_unary_eq hvalid hη hδ, Word.len_unary]

theorem mo_gH_eq : gH (cdata s, Word.unary ⌈1 / s.η⌉₊) = s.h := by
  unfold gH
  rw [mp_cH_unary_eq hvalid hη hδ, Word.len_unary]

end Valid

theorem mOutput_eq (ob : MData → Draw ℚ)
    (hrun : ∀ s : Estimator.Setup, s.g.valid → unitError s.η → unitError s.δ → ∀ w : Bit.Bits,
      (ob (cdata s, Word.unary ⌈1 / s.η⌉₊)).run w = s.oneBatch.run w)
    (s : Estimator.Setup) (hvalid : s.g.valid) (hη : unitError s.η) (hδ : unitError s.δ)
    (w : Bit.Bits) :
    mOutput ob (cdata s, Word.unary ⌈1 / s.η⌉₊) w = s.output w := by
  have hcap := mo_gCap_eq hvalid hη hδ
  have hbat := mo_gBatches_eq hvalid hη hδ
  have hh := mo_gH_eq hvalid hη hδ
  have hF := mem_cFailed s hvalid hη.1 hη.2
  have hsub : cFailed (cdata s) ⊆ cComps (cdata s) := fun L hL => List.mem_of_mem_filter hL
  have hnd : (cFailed (cdata s)).Nodup := (mg_cComps_nodup s).filter _
  have hz := cZeroCase_spec s hF hsub
  have hcorr := cCorrection_spec s hvalid hη.1 hη.2 hF hnd hsub
  have hbv : ∀ v : Bit.Bits,
      mBatchValue ob (cdata s, Word.unary ⌈1 / s.η⌉₊) v = s.batchValue v := by
    intro v
    unfold mBatchValue Estimator.Setup.batchValue
    rw [hcap, hrun s hvalid hη hδ]
    rcases s.oneBatch.run (v.take s.cap) with _ | ⟨z, w'⟩ <;> rfl
  have hmed : mMedian ob (cdata s, Word.unary ⌈1 / s.η⌉₊) w = s.median w := by
    unfold mMedian Estimator.Setup.median
    simp only [hbv, hcap, hbat, cHalf_spec]
  unfold mOutput Estimator.Setup.output
  dsimp only
  rw [hcorr, hh, cQ_spec, cBlankWeight_spec, hmed]
  by_cases h : s.zeroCase
  · rw [if_pos (hz.2 h), if_pos h]
  · rw [if_neg (fun h' => h (hz.1 h')), if_neg h]

/-! ## Polynomial time -/

theorem mo_gCap_pt : PT (fun a : MData => gCap a) := PT.len cCap_unary_pt

/-- The batch value through `Option.elim`, on raw words.  (Kept as a separate equation: a
direct unification would make `whnf` evaluate the cap `gCap`.) -/
theorem mo_bv_eq (ob : MData → Draw ℚ) (p : MData × Word) :
    (drawRun ob (p.1, Word.ofList ((Word.toList p.2).take (gCap p.1)))).elim (1 : ℚ)
      (fun q => q.1) = mBatchValue ob p.1 p.2 := by
  unfold mBatchValue drawRun Word.ofList Word.toList
  rcases (ob p.1).run (List.take (gCap p.1) p.2) with _ | ⟨z, w'⟩ <;> rfl

theorem mo_batchValue_pt (ob : MData → Draw ℚ) (hob : PTD ob) :
    PT (fun p : MData × Word => mBatchValue ob p.1 p.2) := by
  have hk : PT (fun p : MData × Word => gCap p.1) :=
    PT.comp (f := gCap) (g := fun p : MData × Word => p.1) mo_gCap_pt (PT.fst PT.id)
  have ht : PT (fun p : MData × Word => Word.ofList ((Word.toList p.2).take (gCap p.1))) :=
    PT.ofList (PT.take hk (PT.toList (PT.snd PT.id)))
  have hr : PT (fun p : MData × Word =>
      drawRun ob (p.1, Word.ofList ((Word.toList p.2).take (gCap p.1)))) :=
    PT.comp (f := drawRun ob)
      (g := fun p : MData × Word => (p.1, Word.ofList ((Word.toList p.2).take (gCap p.1))))
      hob.1 (PT.prodMk (PT.fst PT.id) ht)
  have he := PT.option_elim (o := fun p : MData × Word =>
      drawRun ob (p.1, Word.ofList ((Word.toList p.2).take (gCap p.1))))
    (g := fun _ => (1 : ℚ)) (f := fun (_ : MData × Word) (q : ℚ × Word) => q.1)
    hr (PT.const _) (PT.fst (PT.snd PT.id))
  exact he.congr (mo_bv_eq ob)

/-- The median through the list operations of `Proofs/BitListOps.lean`, on raw words. -/
theorem mo_median_eq (ob : MData → Draw ℚ) (p : MData × Word) :
    (((List.range (gBatches p.1)).map (fun i =>
      mBatchValue ob p.1 (Word.ofList ((Word.toList p.2).drop (i * gCap p.1))))).mergeSort
        (fun x y => decide (x ≤ y)))[cHalf p.1.1]?.getD 1 = mMedian ob p.1 p.2 := by
  unfold mMedian Word.ofList Word.toList
  rfl

theorem mo_median_pt (ob : MData → Draw ℚ) (hob : PTD ob) :
    PT (fun p : MData × Word => mMedian ob p.1 p.2) := by
  have hR : PT (fun p : MData × Word => List.range (gBatches p.1)) :=
    PT.range_len (cBatches_unary_pt.comp (PT.fst PT.id))
  have hk : PT (fun q : (MData × Word) × ℕ => gCap q.1.1) :=
    PT.comp (f := gCap) (g := fun q : (MData × Word) × ℕ => q.1.1) mo_gCap_pt
      (PT.fst (PT.fst PT.id))
  have hd : PT (fun q : (MData × Word) × ℕ =>
      Word.ofList ((Word.toList q.1.2).drop (q.2 * gCap q.1.1))) :=
    PT.ofList (PT.drop (PT.mul (PT.snd PT.id) hk) (PT.toList (PT.snd (PT.fst PT.id))))
  have hf := PT.comp (f := fun p : MData × Word => mBatchValue ob p.1 p.2)
      (g := fun q : (MData × Word) × ℕ =>
        (q.1.1, Word.ofList ((Word.toList q.1.2).drop (q.2 * gCap q.1.1))))
      (mo_batchValue_pt ob hob) (PT.prodMk (PT.fst (PT.fst PT.id)) hd)
  dsimp only at hf
  have hm := PT.map (xs := fun p : MData × Word => List.range (gBatches p.1))
    (f := fun (p : MData × Word) (i : ℕ) =>
      mBatchValue ob p.1 (Word.ofList ((Word.toList p.2).drop (i * gCap p.1)))) hR hf
  have hs := PT.rat_mergeSort hm
  have hc : PT (fun p : MData × Word => cHalf p.1.1) := mp_cHalf_comp (PT.fst (PT.fst PT.id))
  have hg := PT.getD (PT.getElem? hs hc) (PT.const (1 : ℚ))
  exact hg.congr (mo_median_eq ob)

theorem mOutput_pt (ob : MData → Draw ℚ) (hob : PTD ob) :
    PT (fun p : MData × Word => mOutput ob p.1 p.2) := by
  have h1 : PT (fun p : MData × Word => p.1) := PT.fst PT.id
  have hz : PT (fun p : MData × Word => decide (cZeroCase p.1.1 (cFailed p.1.1) = true)) :=
    PT.dec_true (mc_cZeroCase_comp (PT.fst h1) (md_cFailed_comp (PT.fst h1)))
  have hc : PT (fun p : MData × Word => cCorrection p.1.1 (cFailed p.1.1)) :=
    mc_cCorrection_comp (PT.fst h1) (md_cFailed_comp (PT.fst h1))
  have hHw : PT (fun p : MData × Word =>
      Word.unary (min (cH p.1.1 (cFailed p.1.1)) (mp_bound p.1))) :=
    PT.comp (f := fun a : MData => Word.unary (min (cH a.1 (cFailed a.1)) (mp_bound a)))
      (g := fun p : MData × Word => p.1) cH_unary_pt h1
  have hH : PT (fun p : MData × Word => gH p.1) := PT.len hHw
  have hQ : PT (fun p : MData × Word => cQ p.1.1) := mc_cQ_comp (PT.fst h1)
  have hcond : PT (fun p : MData × Word => decide (gH p.1 * cQ p.1.1 = 0)) :=
    PT.dec_eq (PT.mul hH hQ) (PT.const 0)
  have hpow : PT (fun p : MData × Word => cBlankWeight p.1.1 ^ gH p.1) :=
    PT.rat_pow_len (mp_cBlankWeight_comp (PT.fst h1)) hHw
  have hin := PT.ite hcond hpow (mo_median_pt ob hob)
  have hout := PT.ite hz (PT.const (0 : ℚ)) (PT.rat_mul hc hin)
  exact hout

/-! ## The program -/



/-- The machine data computed from the input `(g, η, δ, Word.unary ⌈1/η⌉₊)` of the exit. -/
theorem mo_mdata_pt : PT (fun p : {g : CountInput // g.valid} × ℚ × ℚ × Word =>
    ((cdata ⟨p.1.1, p.2.1, p.2.2.1⟩, p.2.2.2) : MData)) := by
  have h0 : PT (fun p : {g : CountInput // g.valid} × ℚ × ℚ × Word => (⟨p.1.1⟩ : RawCount)) :=
    PT.of_enc (PT.subtype_val (PT.fst PT.id)) (fun _ => rfl)
  have h1 := PT.comp (f := fun c : RawCount => BitLib.parseCount c.g)
    (g := fun p : {g : CountInput // g.valid} × ℚ × ℚ × Word => (⟨p.1.1⟩ : RawCount))
    PT.parseCount h0
  dsimp only at h1
  have h2 := PT.prodMk (PT.prodMk h1 (PT.prodMk (PT.fst (PT.snd PT.id))
    (PT.fst (PT.snd (PT.snd PT.id))))) (PT.snd (PT.snd (PT.snd PT.id)))
  simp only [cdata]
  exact h2

/-- Transport of a statement about all tapes along an equality of lengths. -/
theorem mo_tape_transport {n m : ℕ} (h : n = m) {P : Bit.Bits → Prop}
    (H : ∀ u : Bit.Tape n, P (List.ofFn u)) (u : Bit.Tape m) : P (List.ofFn u) := by
  subst h
  exact H u

theorem machine_of_oneBatch (ob : MData → Draw ℚ) (hob : PTD ob)
    (hrun : ∀ s : Estimator.Setup, s.g.valid → unitError s.η → unitError s.δ → ∀ w : Bit.Bits,
      (ob (cdata s, Word.unary ⌈1 / s.η⌉₊)).run w = s.oneBatch.run w) :
    ∃ (M : Bit.Program) (B : Bit.Budget), ∀ g : CountInput, g.valid → ∀ η δ : ℚ,
      unitError η → unitError δ → ∀ fuel : ℕ,
        B.atSize ((randInput g.word η δ).length + ⌈1 / η⌉₊ + precision δ) ≤ fuel →
        ∀ u : Bit.Tape (Estimator.Setup.tapeLength ⟨g, η, δ⟩),
          M.run fuel (randInput g.word η δ) (List.ofFn u)
            = some (Bit.rat ((⟨g, η, δ⟩ : Estimator.Setup).output (List.ofFn u))) := by
  have hA := mo_mdata_pt
  have hℓ := PT.comp
    (f := fun a : MData => Word.unary (min (cTapeLength a.1) (mp_bound a)))
    (g := fun p : {g : CountInput // g.valid} × ℚ × ℚ × Word =>
      ((cdata ⟨p.1.1, p.2.1, p.2.2.1⟩, p.2.2.2) : MData)) cTapeLength_unary_pt hA
  dsimp only at hℓ
  have hF := PT.comp (f := fun p : MData × Word => mOutput ob p.1 p.2)
    (g := fun q : ({g : CountInput // g.valid} × ℚ × ℚ × Word) × Word =>
      (((cdata ⟨q.1.1.1, q.1.2.1, q.1.2.2.1⟩, q.1.2.2.2) : MData), q.2))
    (mOutput_pt ob hob)
    (PT.prodMk (PT.comp (f := fun p : {g : CountInput // g.valid} × ℚ × ℚ × Word =>
      ((cdata ⟨p.1.1, p.2.1, p.2.2.1⟩, p.2.2.2) : MData))
      (g := fun q : ({g : CountInput // g.valid} × ℚ × ℚ × Word) × Word => q.1) hA
      (PT.fst PT.id)) (PT.snd PT.id))
  dsimp only at hF
  obtain ⟨M, B, hM⟩ := exact_of_pt (I := CountInput) (P := CountInput.problem)
    (ok := CountInput.valid) (fun _ => rfl) hℓ hF
  refine ⟨M, B, fun g hg η δ hη hδ fuel hfuel u => ?_⟩
  have h1 := hM g hg η δ hη hδ fuel hfuel
  dsimp only at h1
  have hT := mp_cTapeLength_unary_eq (s := ⟨g, η, δ⟩) hg hη hδ
  dsimp only at hT
  have hlen : (Word.unary (min (cTapeLength (cdata ⟨g, η, δ⟩))
      (mp_bound (cdata ⟨g, η, δ⟩, Word.unary ⌈1 / η⌉₊)))).len =
      (⟨g, η, δ⟩ : Estimator.Setup).tapeLength := by
    rw [hT, Word.len_unary]
  refine mo_tape_transport hlen (P := fun w => M.run fuel (randInput g.word η δ) w =
    some (Bit.rat ((⟨g, η, δ⟩ : Estimator.Setup).output w))) (fun u' => ?_) u
  have h2 := h1 u'
  have h3 := mOutput_eq ob hrun ⟨g, η, δ⟩ hg hη hδ (List.ofFn u')
  dsimp only at h3
  simp only [raw] at h2
  rw [h3] at h2
  exact h2

end Forest.Est
