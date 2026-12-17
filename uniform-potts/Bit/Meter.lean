import Bit.AssembleJob
import Bit.Exceptions
/-! Explicit programs with a work counter on each tape.
The per-tape counter includes preparation even in the zero branch.
The width-dependent charge for control and address words is applied
separately at the final interface. -/
open Finset Potts Potts.Final
namespace Bit.Work
noncomputable section

structure Machine where
  bits : ℕ
  run : Wire.Bits bits → Job ℚ

def Machine.erase (M : Machine) : Program := ⟨M.bits,fun w => (M.run w).out⟩

def supportCost (n : ℕ) := 8*(n+1)^2
def listCost (n : ℕ) := rankCost n + jobCost n n n n + supportCost n
def colorCost (n : ℕ) := 4 + (reduceCost n n + jobCost n n n n) + supportCost n

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
  [DecidableRel G.Adj] (A : V → Finset ℕ) (β : Sym2 V → ℚ) (q : ℕ) (ε δ : ℚ)

def listMass := listSize G A + publicWidth A + dataWidth G β ε δ + invUp ε + Nat.clog 2 (invUp δ)
def colorMass := Fintype.card V + G.edgeFinset.card + 2 + colorWidth q ε δ +
    invUp ε + Nat.clog 2 (invUp δ)

def listMachine : Machine :=
  let ranks := rankJob A
  let γ := sparse G β
  let n := Fintype.card V
  ⟨finalLen G ranks.out (unionSize A) γ ε δ,fun w =>
    ((job G ranks.out (unionSize A) γ ε δ w).pad ranks.ticks).pad (supportCost n)⟩

def colorMachine : Machine :=
  let m := G.edgeFinset.card
  let n := Fintype.card V
  if 2 * (m:ℚ) < ε*q then
    ⟨0,fun _ => ((power q n).pad 4).pad (supportCost n)⟩
  else
    ⟨finalLen G (fun _ => range q) q (fun _ => 0) ε δ,
      fun w => ((job G (fun _ => range q) q (fun _ => 0) ε δ w).pad 4).pad (supportCost n)⟩

lemma list_erases : (listMachine G A β ε δ).erase = listProgram G A β ε δ := by
  unfold listMachine Machine.erase listProgram
  dsimp only
  congr 1
  funext w
  exact job_out _ _ _ _ _ _ w

lemma color_erases : (colorMachine G q ε δ).erase = colorProgram G q ε δ := by
  unfold colorMachine colorProgram
  dsimp only
  split
  · simp [Machine.erase,out_pad,power_out]
  · unfold Machine.erase
    congr 1
    funext w
    exact job_out _ _ _ _ _ _ w

lemma support_mono {a b : ℕ} (h : a ≤ b) : supportCost a ≤ supportCost b := by
  unfold supportCost
  gcongr

variable {G A β q ε δ} {M : ℕ}

lemma list_ticks (hb : ∀ e ∈ G.edgeFinset, 0 ≤ β e ∧ β e ≤ 1)
    (hs : ∀ i, ∑ e ∈ G.incidenceFinset i, (1-β e) ≤ ((A i).card:ℚ))
    (he : 0 < ε) (he1 : ε < 1) (hd : 0 < δ) (hd1 : δ < 1)
    (hm : listMass G A β ε δ ≤ M) (w : Wire.Bits (listMachine G A β ε δ).bits) :
    ((listMachine G A β ε δ).run w).ticks ≤ listCost M := by
  unfold listMass listSize at hm
  have hn : Fintype.card V ≤ M := by omega
  have hA := card_nameSet_le A
  have hc : Control G (unionSize A) ε δ M M M :=
    ⟨by simp only [unionSize,nameSet] at *; omega, by omega, by omega, he,he1,hd,hd1⟩
  have hL (i : V) : ∑ e ∈ G.incidenceFinset i, (1 - sparse G β e) ≤
      ((namesList A i).card : ℚ) := by
    rw [card_namesList,sparse_spare]
    exact hs i
  obtain ⟨hu,_,hv⟩ := data_fits G β ε δ
  have hk : dataWidth G β ε δ ≤ M := by omega
  have ht := job_ticks hc (namesList_subset A) (hu.mono hk)
    (fun e => (hv e).mono hk) (sparse_factor hb) hL w
  apply Nat.add_le_add _ (support_mono hn)
  rw [Nat.add_comm (rankCost M)]
  exact Nat.add_le_add ht (rank_ticks A hn (by omega))

def paletteMass (m : ℕ) := m + 2*m*m

lemma color_ticks (hΔ : G.maxDegree ≤ q)
    (he : 0 < ε) (he1 : ε < 1) (hd : 0 < δ) (hd1 : δ < 1)
    (hm : colorMass G q ε δ ≤ M) (w : Wire.Bits (colorMachine G q ε δ).bits) :
    ((colorMachine G q ε δ).run w).ticks ≤ colorCost (paletteMass M) := by
  unfold colorMass colorWidth at hm
  have hm' : M ≤ paletteMass M := Nat.le_add_right ..
  have hn : Fintype.card V ≤ paletteMass M := by omega
  have hk : Nat.clog 2 q ≤ paletteMass M := by omega
  revert w
  unfold colorMachine
  dsimp only
  by_cases h : 2 * (G.edgeFinset.card:ℚ) < ε * q
  · rw [if_pos h]
    unfold colorCost
    intro w
    apply Nat.add_le_add _ (support_mono hn)
    have hp := power_ticks ((Fits.binary q).mono hk) hn
    change (power q (Fintype.card V)).ticks + 4 ≤ _
    omega
  · rw [if_neg h]
    unfold colorCost
    intro w
    have hsize : Fintype.card V + G.edgeFinset.card + q + 2 ≤ paletteMass M := by
      have hp := (palette_bound G q ε he h).trans
        (Nat.mul_le_mul (Nat.mul_le_mul_left 2 (show G.edgeFinset.card ≤ M by omega))
          (show invUp ε ≤ M by omega))
      unfold paletteMass
      omega
    have hc : Control G q ε δ (paletteMass M) (paletteMass M) (paletteMass M) :=
      ⟨hsize,by omega,by omega,he,he1,hd,hd1⟩
    have ht := job_ticks (A := fun _ => range q) (β := fun _ => 0) hc
      (fun _ => Subset.rfl) ((Fits.input ε).mono (show height ε ≤ paletteMass M by omega))
      (fun _ => Fits.zero.mono (Nat.zero_le _)) (fun _ _ => ⟨le_rfl,zero_le_one⟩)
      (ordinary_spare hΔ)
    apply Nat.add_le_add _ (support_mono hn)
    rw [Nat.add_comm 4]
    exact Nat.add_le_add_right ((ht _).trans (Nat.le_add_left ..)) _

end
end Bit.Work
