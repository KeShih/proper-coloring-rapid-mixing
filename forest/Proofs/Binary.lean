import Proofs.BinaryTransfer
import Proofs.Estimator

/-! Theorem C with binary input, a deterministic zero test and one fixed
polynomial-time probabilistic bit program for every promised instance. -/

set_option autoImplicit false
noncomputable section
namespace Forest.Solutions
open Forest.BitLib Forest.Est

/-- The exact zero test and the FPRAS for ordinary colorings with q ≥ Δ. -/
theorem binary : Forest.BinaryCount := by
  refine Binary.transfer
    (fun d => cZeroCase d (cFailed d))
    (mc_cZeroCase_comp PT.id (md_cFailed_comp PT.id))
    (fun g hg => zeroDecide_spec g hg)
    (fun a => Word.unary (min (cTapeLength a.1) (mp_bound a))) cTapeLength_unary_pt
    (fun p => mOutput mOneBatch p.1 p.2) (mOutput_pt _ mOneBatch_ptd) ?_
  intro g hg η δ hη hδ
  let s : Estimator.Setup := ⟨g, η, δ⟩
  have hdata : Binary.data g η δ = (cdata s, Word.unary ⌈1 / s.η⌉₊) := rfl
  rw [hdata]
  dsimp only
  rw [mp_cTapeLength_unary_eq (s := s) hg hη hδ, Word.len_unary]
  have out : ∀ w, mOutput mOneBatch (cdata s, Word.unary ⌈1 / s.η⌉₊) w = s.output w :=
    mOutput_eq mOneBatch mOneBatch_run s hg hη hδ
  simp only [Binary.Accurate, out, raw]
  exact ⟨fun t => output_nonneg_and_zero_iff s hg hη.1 hη.2 (List.ofFn t),
    estimator_correct s hg hη.1 hη.2 hδ.1 hδ.2⟩

end Forest.Solutions
