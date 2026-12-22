import Potts.Rotor.Count
import Potts.Rotor.Test
import Potts.Model.Defs

/-! # The rotor bounds in the encoding of `Potts.Model.Defs`

States of the Potts model carry, at each site `v`, a public label of
`A v ⊆ range p` or the private blank `Potts.blank p v ≥ p`. Proper states
of `G` with lists `fullList A p` correspond to hard partial colorings
(`none` for the blank), preserving the number of blanks. Hence:

* `rotor_proliferation`: the repair bound `N_{k+1} ≤ 100 (n+1)^6 N_k` for
  every `k`, in exactly the form of the zero-spare `Proliferation`;
* `rotorTest_iff_nonempty`: the rotor test is an exact zero test for
  `Ω G A`.
-/

open Finset ColoringFiveQuarters

set_option linter.unusedSectionVars false

namespace Potts.Rotor

variable {V : Type*} [Fintype V] [DecidableEq V] {C : Type*} [DecidableEq C]

variable {G : SimpleGraph V} [DecidableRel G.Adj]

theorem colorable_iff_nonempty {L : V → Finset C} : Colorable G univ L ↔ (Ω G L).Nonempty := by
  constructor
  · rintro ⟨σ, h1, h2⟩
    exact ⟨σ, (mem_Ω_iff ..).mpr ⟨fun v => h1 v (mem_univ v),
      fun u v huv => h2 u (mem_univ u) v (mem_univ v) huv⟩⟩
  · rintro ⟨σ, hσ⟩
    obtain ⟨h1, h2⟩ := (mem_Ω_iff ..).mp hσ
    exact ⟨σ, fun v _ => h1 v, fun u _ v _ huv => h2 u v huv⟩

/-- The Potts encoding of a partial coloring. -/
noncomputable def encode (p : ℕ) (x : V → Option ℕ) : V → ℕ := fun v => (x v).getD (Potts.blank p v)

/-- The decoding of a Potts state: private blanks become `none`. -/
noncomputable def decodePotts (p : ℕ) (y : V → ℕ) : V → Option ℕ :=
  fun v => if y v = Potts.blank p v then none else some (y v)

theorem le_blank (p : ℕ) (v : V) : p ≤ Potts.blank p v := by
  simp [Potts.blank]

theorem blank_inj {p : ℕ} {u v : V} (h : Potts.blank p u = Potts.blank p v) : u = v := by
  simp only [Potts.blank, Nat.add_left_cancel_iff] at h
  exact (Fintype.equivFin V).injective (Fin.ext h)

theorem decodePotts_mem {A : V → Finset ℕ} {p : ℕ} {k : ℕ}
    {y : V → ℕ} (hy : y ∈ (Ω G (Potts.fullList A p)).filter (fun x => (Potts.blanks p x).card = k)) :
    decodePotts p y ∈ level G A k := by
  obtain ⟨hyΩ, hyk⟩ := mem_filter.mp hy
  obtain ⟨hL, hP⟩ := (mem_Ω_iff ..).mp hyΩ
  rw [mem_level]
  refine ⟨⟨fun v c hc => ?_, fun u v huv c hu hv => ?_⟩, ?_⟩
  · simp only [decodePotts] at hc
    split_ifs at hc with h
    cases hc
    have := hL v
    rw [Potts.fullList, mem_insert] at this
    exact this.resolve_left h
  · simp only [decodePotts] at hu hv
    split_ifs at hu hv with h1 h2
    exact hP u v huv ((Option.some.inj hu).trans (Option.some.inj hv).symm)
  · rw [← hyk]
    congr 1
    ext v
    simp [blanksOf, Potts.blanks, decodePotts]

theorem encode_mem {A : V → Finset ℕ} {p : ℕ} (hA : ∀ v, A v ⊆ range p) {k : ℕ}
    {x : V → Option ℕ} (hx : x ∈ level G A k) :
    encode p x ∈ (Ω G (Potts.fullList A p)).filter (fun x => (Potts.blanks p x).card = k) := by
  obtain ⟨⟨hL, hP⟩, hk⟩ := mem_level.mp hx
  have hlt : ∀ v c, x v = some c → c < Potts.blank p v := fun v c hc =>
    lt_of_lt_of_le (mem_range.mp (hA v (hL v c hc))) (le_blank p v)
  have hnone : ∀ v, encode p x v = Potts.blank p v ↔ x v = none := by
    intro v
    cases h : x v with
    | none => simp [encode, h]
    | some c => simp [encode, h, (hlt v c h).ne]
  refine mem_filter.mpr ⟨(mem_Ω_iff ..).mpr ⟨fun v => ?_, fun u v huv heq => ?_⟩, ?_⟩
  · cases h : x v with
    | none => simp [encode, h, Potts.fullList]
    | some c => simp [encode, h, Potts.fullList, hL v c h]
  · cases hu : x u with
    | none =>
      cases hv : x v with
      | none =>
        simp only [encode, hu, hv, Option.getD_none] at heq
        exact huv.ne (blank_inj heq)
      | some c =>
        simp only [encode, hu, hv, Option.getD_none, Option.getD_some] at heq
        have h1 := mem_range.mp (hA v (hL v c hv))
        have h2 := le_blank p u
        omega
    | some c =>
      cases hv : x v with
      | none =>
        simp only [encode, hu, hv, Option.getD_none, Option.getD_some] at heq
        have h1 := mem_range.mp (hA u (hL u c hu))
        have h2 := le_blank p v
        omega
      | some d =>
        simp only [encode, hu, hv, Option.getD_some] at heq
        subst heq
        exact hP u v huv c hu hv
  · rw [← hk]
    congr 1
    ext v
    simp only [Potts.blanks, blanksOf, mem_filter, mem_univ, true_and]
    exact hnone v

/-- Proper states with `k` private blanks correspond to hard partial
colorings with `k` blanks. -/
theorem card_potts_level {A : V → Finset ℕ} {p : ℕ} (hA : ∀ v, A v ⊆ range p) (k : ℕ) :
    ((Ω G (Potts.fullList A p)).filter (fun x => (Potts.blanks p x).card = k)).card =
      (level G A k).card := by
  refine card_bij' (fun y _ => decodePotts p y) (fun x _ => encode p x)
    (fun y hy => decodePotts_mem hy) (fun x hx => encode_mem hA hx) ?_ ?_
  · intro y _
    ext v
    simp only [encode, decodePotts]
    split_ifs with h
    · simp [h]
    · simp
  · intro x hx
    obtain ⟨⟨hL, -⟩, -⟩ := mem_level.mp hx
    ext v : 1
    simp only [encode, decodePotts]
    rcases Option.eq_none_or_eq_some (x v) with h | ⟨c, h⟩
    · simp [h]
    · have : c ≠ Potts.blank p v :=
        (lt_of_lt_of_le (mem_range.mp (hA v (hL v c h))) (le_blank p v)).ne
      simp [h, this]

/-- **Repair bound in the Potts encoding** (the hypothesis `Proliferation`
of the zero-spare package, with `K = 100 (n+1)^6`). -/
theorem rotor_proliferation {A : V → Finset ℕ} {p : ℕ} (hA : ∀ v, A v ⊆ range p)
    (hd : ∀ v, G.degree v ≤ (A v).card) (hcol : (Ω G A).Nonempty) :
    ∀ k : ℕ, (((Ω G (Potts.fullList A p)).filter
        (fun x => (Potts.blanks p x).card = k + 1)).card : ℝ) ≤
      (100 * ((Fintype.card V : ℝ) + 1) ^ 6) *
        ((Ω G (Potts.fullList A p)).filter (fun x => (Potts.blanks p x).card = k)).card := by
  intro k
  rw [card_potts_level hA, card_potts_level hA]
  have h := level_succ_le hd (colorable_iff_nonempty.mpr hcol) k
  have h' : ((level G A (k + 1)).card : ℝ) ≤ (rotorK (Fintype.card V) : ℝ) * (level G A k).card := by
    exact_mod_cast h
  simpa [rotorK] using h'

/-- **Exact zero test.** With degree lists, the rotor test returns `true`
if and only if a proper `L`-coloring exists. -/
theorem rotorTest_iff_nonempty {L : V → Finset C} (hd : ∀ v, G.degree v ≤ (L v).card) :
    rotorTest G L = true ↔ (Ω G L).Nonempty :=
  (rotorTest_iff hd).trans colorable_iff_nonempty

end Potts.Rotor
