import Endpoint.ReleaseSwitch

/-! # Counting the three kinds of release choices

The indirect and doubleton moves each have one row of inverse data.
Multiply their counts by the corresponding constants before adding
the counts for different types of move.
-/

open Finset ColoringFiveQuarters

namespace Endpoint.Release

variable {V C : Type*} [Fintype V] [DecidableEq V] [DecidableEq C]

def directChoices (P : Finset C) (L : V → Finset C) (p : Finset C) (v : V) (x : V → C) :
    Finset C := (vacancies P L x \ p) ∩ L v

def indirectChoices (P : Finset C) (L : V → Finset C) (p : Finset C) (v : V) (x : V → C) :
    Finset (Σ _ : C, V) := (vacancies P L x \ p).sigma fun e =>
  ((donors P L x p).filter fun z => x z ∈ L v) \ missing L e

def doubletonChoices (G : SimpleGraph V) [DecidableRel G.Adj] (P : Finset C)
    (L : V → Finset C) (p : Finset C) (v : V) (x : V → C) : Finset (Σ _ : V, V) :=
  (nonneighbors G v ∩ donors P L x p).sigma fun u =>
    ((((donors P L x p).filter fun z => x z ∈ L v).filter
      fun z => x z ∈ L u) \ missing L (x u)).erase u

variable {G : SimpleGraph V} [DecidableRel G.Adj] {P p : Finset C}
  {L : V → Finset C} {d : ℕ} {x : V → C}

omit [Fintype V] [DecidableEq V] in
private lemma many_pairs {I : Type*} {A : Finset I}
    {f : I → Finset V} {D m q : ℕ}
    (ha : D ≤ m * A.card) (hf : ∀ i ∈ A, q ≤ 6 * (f i).card) :
    D * q ≤ 6 * m * (A.sigma f).card := by
  have hs := sum_le_sum (s := A) hf
  rw [sum_const, smul_eq_mul, ← mul_sum, ← card_sigma] at hs
  calc
    D * q ≤ m * A.card * q := Nat.mul_le_mul_right q ha
    _ = m * (A.card * q) := by ring
    _ ≤ m * (6 * (A.sigma f).card) := Nat.mul_le_mul_left m hs
    _ = _ := by ring

theorem Dense.count_indirect (hd : Dense G P L d) (hx : x ∈ Ω G L)
    (hp : p.card ≤ 2) (v : V) (hh : 8 * (vacancies P L x).card < P.card)
    (hlarge : 6 ≤ (vacancies P L x).card)
    (hD : (nonneighbors G v).card + 1 ≤ 201 * (vacancies P L x).card) :
    ((nonneighbors G v).card + 1) * P.card ≤
      2412 * (indirectChoices P L p v x).card := by
  unfold indirectChoices
  apply many_pairs (m := 402)
  · have := le_card_sdiff p (vacancies P L x)
    omega
  · intro e he
    exact hd.indirect_choices hx hp hh (mem_sdiff.mp he).1 v

theorem Dense.count_doubleton (hd : Dense G P L d) (hx : x ∈ Ω G L)
    (hp : p.card ≤ 2) (v : V) (hh : 8 * (vacancies P L x).card < P.card)
    (hK : K P L x < 16 * ((vacancies P L x).card + 1))
    (hD : 1000 < (nonneighbors G v).card)
    (hlow : 200 * (vacancies P L x).card < (nonneighbors G v).card) :
    ((nonneighbors G v).card + 1) * P.card ≤
      24 * (doubletonChoices G P L p v x).card := by
  unfold doubletonChoices
  apply many_pairs (m := 4)
  · have := nonneighbor_choices (occupied_subset P L x hd.subset
        ((mem_Ω_iff G L x).mp hx).1) hp hK v hD hlow
    omega
  · intro u hu
    exact hd.doubleton_choices hx hp hh (mem_inter.mp hu).2 v

/-- Small nondegree needs no switches for positive pins. For exact-support
deletion, six light vacancies suffice in that case as well. -/
theorem Dense.release_choices (hd : Dense G P L d) (hx : x ∈ Ω G L)
    (hp : p.card ≤ 2) (v : V)
    (hK : K P L x < 16 * ((vacancies P L x).card + 1))
    (hlarge : 1000 < (nonneighbors G v).card ∨ 6 ≤ (vacancies P L x).card) :
    ((nonneighbors G v).card + 1) * P.card ≤
      20 * P.card * (directChoices P L p v x).card +
      2412 * (indirectChoices P L p v x).card +
      24 * (doubletonChoices G P L p v x).card := by
  by_cases hh : P.card ≤ 8 * (vacancies P L x).card
  · have hdir : P.card ≤ 10 * (directChoices P L p v x).card := hd.direct_choices x hp hh v
    have hD : (nonneighbors G v).card + 1 ≤ 2 * P.card := by
      rw [nonneighbors_card]
      have := hd.degree v
      have := hd.small
      have := hd.large
      omega
    have hs : ((nonneighbors G v).card + 1) * P.card ≤
        20 * P.card * (directChoices P L p v x).card := by
      calc
        _ ≤ 2 * (10 * (directChoices P L p v x).card) * P.card :=
          Nat.mul_le_mul_right _ (hD.trans (Nat.mul_le_mul_left _ hdir))
        _ = _ := by ring
    omega
  · have hsmall := lt_of_not_ge hh
    by_cases hlow : 1000 < (nonneighbors G v).card ∧
        200 * (vacancies P L x).card < (nonneighbors G v).card
    · have := hd.count_doubleton hx hp v hsmall hK hlow.1 hlow.2
      omega
    · have := hd.count_indirect hx hp v hsmall (by omega) (by omega)
      omega

end Endpoint.Release
