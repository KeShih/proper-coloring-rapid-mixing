import Bit.Meter
import Bit.Growth
/-! Uniform worst-case bounds in the register model. The quantifier order
fixes the polynomial before any graph, palette, edge factor or tape. -/
open Finset Potts Potts.Final Thermal.Exceptions
namespace Bit.Work
open Growth
noncomputable section

/-- Charge index, loop and memory operations as well. In t register
instructions the address space need contain only the input, the random
tape, and t new registers. We charge a conservative polynomial in that
quantity on each instruction, in addition to operand-specific charges. -/
def charge (i b t : ℕ) := (t+1)*fee (i+b+t+2)

def Machine.time (M : Machine) (i : ℕ) (w : Wire.Bits M.bits) :=
  charge i M.bits (M.run w).ticks

def Scheme (M : Machine) (z : ℝ) (ε δ : ℚ) (m B : ℕ) : Prop :=
  Estimate M.erase.real.bits M.erase.real.run z ε δ ∧
    M.bits ≤ B ∧ ∀ w, M.time m w ≤ B ∧ Fits B (M.run w).out

def allowance (m b t k : ℕ) := b+charge m b t+k

lemma charge_mono {i j a b t u : ℕ} (hi : i ≤ j) (ha : a ≤ b) (ht : t ≤ u) :
    charge i a t ≤ charge j b u :=
  Nat.mul_le_mul (Nat.succ_le_succ ht) (fee_mono (by omega))

lemma scheme_of {P : Machine} {z : ℝ} {ε δ : ℚ} {m b k t : ℕ}
    (h : Estimate P.erase.real.bits P.erase.real.run z ε δ)
    (hb : P.bits ≤ b) (hw : ∀ w, Fits k (P.run w).out)
    (ht : ∀ w, (P.run w).ticks ≤ t) :
    Scheme P z ε δ m (allowance m b t k) := by
  unfold allowance
  refine ⟨h,by omega,fun w => ⟨?_, (hw w).mono (by omega)⟩⟩
  exact (charge_mono (le_refl m) hb (ht w)).trans (by omega)

def joint (s t : ℕ) := allowance s (tapeBound t t t)
    (listCost t + colorCost t) (resultWidth t t t + t*t)

lemma joint_poly {s t : ℕ → ℕ} (hs : Poly s) (ht : Poly t) :
    Poly (fun n => joint (s n) (t n)) := by
  have hq := p_jobCost ht ht ht ht
  have hp : Poly (fun n => supportCost (t n)) :=
    (Poly.const 8).mul ((ht.add (Poly.const 1)).pow 2)
  have hl : Poly (fun n => listCost (t n)) := ((p_rankCost ht).add hq).add hp
  have hc : Poly (fun n => colorCost (t n)) :=
    ((Poly.const 4).add ((p_reduceCost ht ht).add hq)).add hp
  have hb := p_tapeBound ht ht ht
  have hu := hl.add hc
  have hk := (p_resultWidth ht ht ht).add (ht.mul ht)
  exact (hb.add ((hu.add (Poly.const 1)).mul
    (p_fee (((hs.add hb).add hu).add (Poly.const 2))))).add hk

lemma joint_check {P : Machine} {z : ℝ} {ε δ : ℚ} {i n N K : ℕ}
    (h : Guarantee P.erase z ε δ N K)
    (hn : N ≤ n) (hk : K ≤ n) (he : invUp ε ≤ n) (hd : Nat.clog 2 (invUp δ) ≤ n)
    (ht : ∀ w, (P.run w).ticks ≤ listCost n + colorCost n) :
    Scheme P z ε δ i (joint i n) := by
  refine scheme_of h.1 (h.2.1.trans (tape_mono hn he hd)) (fun w => ?_) ht
  exact (h.2.2 w).mono (Nat.add_le_add (result_mono hn he hk) (Nat.mul_le_mul hn hk))

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {A : V → Finset ℕ} {β : Sym2 V → ℚ} {q : ℕ} {ε δ : ℚ}

lemma list_scheme (hb : ∀ e ∈ G.edgeFinset, 0 ≤ β e ∧ β e ≤ 1)
    (hs : ∀ i, ∑ e ∈ G.incidenceFinset i, (1-β e) ≤ ((A i).card:ℚ))
    (he : 0 < ε) (he1 : ε < 1) (hd : 0 < δ) (hd1 : δ < 1) :
    let m := listMass G A β ε δ
    Scheme (listMachine G A β ε δ) (trueZ G β A) ε δ m (joint m m) := by
  have h := (list_rational hb hs he he1 hd hd1).2
  rw [← list_erases] at h
  apply joint_check h <;> try unfold listMass; omega
  intro w
  exact (list_ticks hb hs he he1 hd hd1 le_rfl w).trans (Nat.le_add_right ..)

lemma color_scheme (hΔ : G.maxDegree ≤ q) (he : 0 < ε) (he1 : ε < 1)
    (hd : 0 < δ) (hd1 : δ < 1) :
    let m := colorMass G q ε δ
    Scheme (colorMachine G q ε δ) (count G q) ε δ m (joint m (paletteMass m)) := by
  have h := color_rational hΔ he he1 hd hd1
  rw [← color_erases] at h
  let m := colorMass G q ε δ
  have hm : m ≤ paletteMass m := Nat.le_add_right ..
  have h1 : invUp ε ≤ m := by unfold m colorMass; omega
  have h2 : Nat.clog 2 (invUp δ) ≤ m := by unfold m colorMass; omega
  have hk : colorWidth q ε δ ≤ m := by unfold m colorMass; omega
  have hn : countSize G ε ≤ paletteMass m := by
    have hm1 : Fintype.card V + G.edgeFinset.card + 2 ≤ m := by unfold m colorMass; omega
    have hg := Nat.mul_le_mul (Nat.mul_le_mul_left 2 (show G.edgeFinset.card ≤ m by omega)) h1
    unfold countSize paletteMass
    omega
  apply joint_check h hn (hk.trans hm) (h1.trans hm) (h2.trans hm)
  intro w
  exact (color_ticks hΔ he he1 hd hd1 le_rfl w).trans (Nat.le_add_left ..)

lemma scheme_mono {P : Machine} {z : ℝ} {ε δ : ℚ} {m a b : ℕ}
    (h : Scheme P z ε δ m a) (hb : a ≤ b) : Scheme P z ε δ m b :=
  ⟨h.1,h.2.1.trans hb,fun w => ⟨(h.2.2 w).1.trans hb,(h.2.2 w).2.mono hb⟩⟩

end
end Bit.Work
