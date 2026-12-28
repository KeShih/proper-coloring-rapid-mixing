import Proofs.EstMDecide
import Proofs.EstMCount
import Proofs.EstZeroConv

/-!
# Est: the exact zero test on the bit machine

`Forest.zeroTest CountInput.problem CountInput.valid`, the first conjunct of `Estimator114`.

The machine fixes `η = δ = 1/2` internally: `Z = 0 ⟺ zeroCase` holds for every `0 < η < 1`
(`EstZeroConv.zero_iff`).  It parses the word (`PT.parseCount`), decides the failed hard
components (`cFailed`, Corollary `count:family` via `EstMDecide`) and tests whether one of them has
zero factor sum (`cZeroCase`).
-/

set_option autoImplicit false
noncomputable section
open scoped Classical
namespace Forest.Est
open Forest Forest.Estimator Forest.BitLib

/-- A counting input is encoded by its word. -/
noncomputable instance instCodeCountInput : Code CountInput := ⟨fun g => g.word⟩

/-- The setup used by the zero test. -/
def zeroSetup (g : CountInput) : Estimator.Setup := ⟨g, 1 / 2, 1 / 2⟩

/-- The decision computed by the machine. -/
def zeroDecide (g : CountInput) : Bool :=
  cZeroCase (cdata (zeroSetup g)) (cFailed (cdata (zeroSetup g)))

theorem zeroDecide_spec (g : CountInput) (hg : g.valid) : zeroDecide g = true ↔ g.Z = 0 := by
  set s := zeroSetup g with hs
  have hη0 : 0 < s.η := by rw [hs]; norm_num [zeroSetup]
  have hη1 : s.η < 1 := by rw [hs]; norm_num [zeroSetup]
  have hvalid : s.g.valid := hg
  have hF : ∀ C : Finset (Fin s.g.n), vlist C ∈ cFailed (cdata s) ↔ C ∈ s.failed :=
    fun C => mem_cFailed s hvalid hη0 hη1 C
  have hsub : cFailed (cdata s) ⊆ cComps (cdata s) := fun L hL => List.mem_of_mem_filter hL
  unfold zeroDecide
  rw [← hs, cZeroCase_spec s hF hsub]
  exact (zero_iff s hvalid hη0 hη1).symm

theorem cdata_zeroSetup_pt : PT (fun g : CountInput => cdata (zeroSetup g)) := by
  have h0 : PT (fun g : CountInput => (⟨g⟩ : RawCount)) := PT.of_enc PT.id (fun _ => rfl)
  have h1 : PT (fun g : CountInput => BitLib.parseCount g) := PT.parseCount.comp h0
  have h2 : PT (fun g : CountInput => ((BitLib.parseCount g, (1 / 2 : ℚ), (1 / 2 : ℚ)) : CData)) :=
    h1.prodMk ((PT.const (1 / 2 : ℚ)).prodMk (PT.const (1 / 2 : ℚ)))
  exact h2

theorem zeroDecide_pt : PT zeroDecide := by
  have h := mc_cZeroCase_comp cdata_zeroSetup_pt (md_cFailed_comp cdata_zeroSetup_pt)
  exact h

/-- **The exact zero test.** -/
theorem countInput_zeroTest : zeroTest CountInput.problem CountInput.valid := by
  refine zeroTest_of_pt (I := CountInput) (P := CountInput.problem) (ok := CountInput.valid)
    (fun _ => rfl) (f := fun g => zeroDecide g.1) ?_ (fun g => zeroDecide_spec g.1 g.2)
  have h := zeroDecide_pt
  exact h.comp (PT.subtype_val PT.id)

end Forest.Est
