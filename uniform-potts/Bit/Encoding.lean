import Bit.Partition
import Bit.Counting
/-! Input encodings. Only edges listed in the input can charge a rational
factor. Values of the formal parameter off the graph are discarded. -/
open Finset Potts Potts.Counting Potts.Final
namespace Bit
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (A : V → Finset ℕ) (β : Sym2 V → ℚ)

def sparse (e : Sym2 V) := if e ∈ G.edgeFinset then β e else 0

lemma sparse_Z : trueZ G (sparse G β) A = trueZ G β A := by
  unfold trueZ
  refine sum_congr rfl (fun x _ => prod_congr rfl ?_)
  intro e he
  rw [sparse,if_pos (mono_subset x he)]

lemma sparse_spare (i : V) :
    ∑ e ∈ G.incidenceFinset i, (1 - sparse G β e) =
    ∑ e ∈ G.incidenceFinset i, (1 - β e) := by
  apply sum_congr rfl
  intro e he
  rw [sparse,if_pos (G.incidenceFinset_subset i he)]

def dataWidth (ε δ : ℚ) := height ε + height δ + ∑ e ∈ G.edgeFinset, height (β e)

lemma data_fits (ε δ : ℚ) :
    Fits (dataWidth G β ε δ) ε ∧ Fits (dataWidth G β ε δ) δ ∧
    ∀ e, Fits (dataWidth G β ε δ) (sparse G β e) := by
  unfold dataWidth sparse
  refine ⟨(Fits.input _).mono (by omega),(Fits.input _).mono (by omega), fun e => ?_⟩
  split
  · rename_i he
    exact (Fits.input _).mono ((single_le_sum (f := fun e => height (β e))
      (fun _ _ => Nat.zero_le _) he).trans (Nat.le_add_left ..))
  · exact Fits.zero.mono (Nat.zero_le _)

lemma sparse_factor {G : SimpleGraph V} [DecidableRel G.Adj] {β : Sym2 V → ℚ}
    (hb : ∀ e ∈ G.edgeFinset, 0 ≤ β e ∧ β e ≤ 1) :
    ∀ e ∈ G.edgeFinset, 0 ≤ sparse G β e ∧ sparse G β e ≤ 1 := by
  intro e he
  simpa [sparse,he] using hb e he

def publicWidth := ∑ v, ∑ c ∈ A v, Nat.clog 2 c
lemma name_bound {i : V} {a : ℕ} (ha : a ∈ A i) : a ≤ 2^(publicWidth A) := by
  apply (Nat.le_pow_clog (by decide : 1 < 2) a).trans
  apply Nat.pow_le_pow_right (by decide)
  have h1 : Nat.clog 2 a ≤ ∑ c ∈ A i, Nat.clog 2 c :=
    single_le_sum (f := Nat.clog 2) (fun _ _ => Nat.zero_le _) ha
  exact h1.trans (single_le_sum (f := fun v => ∑ c ∈ A v, Nat.clog 2 c)
    (fun _ _ => Nat.zero_le _) (mem_univ i))
end Bit
