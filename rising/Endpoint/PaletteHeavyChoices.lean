import Endpoint.SupportReleaseImages

/-! # Heavy contacts with few alternative colors

The fixed set B consists of colors missing from the parent's exterior
contacts. A new color outside B leaves a repeated color at the parent.
Only the color assigned to the marked row needs to pass this test.
-/

open Finset ColoringFiveQuarters Endpoint.Release

namespace Endpoint.PaletteHeavy

variable {V C : Type*} [Fintype V] [DecidableEq V] [DecidableEq C]

def direct (P : Finset C) (L : V → Finset C) (B : Finset C) (l : V) (x : V → C) :=
  directChoices P L {x l} l x \ B

def indirect (P : Finset C) (L : V → Finset C) (B : Finset C) (l : V) (x : V → C) :=
  (vacancies P L x \ {x l}).sigma fun e =>
    (((donors P L x {x l}).filter fun z => x z ∈ L l) \ missing L e).filter
      (fun z => x z ∉ B)

def doubleton (G : SimpleGraph V) [DecidableRel G.Adj] (P : Finset C) (L : V → Finset C)
    (B : Finset C) (l : V) (x : V → C) :=
  (nonneighbors G l ∩ donors P L x {x l}).sigma fun u =>
    (((((donors P L x {x l}).filter fun z => x z ∈ L l).filter
      fun z => x z ∈ L u) \ missing L (x u)).erase u).filter (fun z => x z ∉ B)

variable {G : SimpleGraph V} [DecidableRel G.Adj] {P B : Finset C}
  {L : V → Finset C} {l : V} {x : V → C} {d : ℕ}

omit [DecidableEq V] in
private theorem exclude (hB : 50 * B.card ≤ P.card) {s : Finset V}
    (hS : s ⊆ singles P L x) (hs : P.card ≤ 6 * s.card) :
    P.card ≤ 8 * (s.filter (fun z => x z ∉ B)).card := by
  have := filter_singletons P L x s hS B
  omega

omit [Fintype V] [DecidableEq V] in
private lemma many_pairs {I : Type*} {A : Finset I}
    {f : I → Finset V} {D m q : ℕ}
    (ha : D ≤ m * A.card) (hf : ∀ i ∈ A, q ≤ 8 * (f i).card) :
    D * q ≤ 8 * m * (A.sigma f).card := by
  have hs := sum_le_sum (s := A) hf
  rw [sum_const, smul_eq_mul, ← mul_sum, ← card_sigma] at hs
  calc
    D * q ≤ m * A.card * q := Nat.mul_le_mul_right q ha
    _ = m * (A.card * q) := by ring
    _ ≤ m * (8 * (A.sigma f).card) := Nat.mul_le_mul_left m hs
    _ = _ := by ring

theorem indirect_count (hd : Dense G P L d) (hx : x ∈ Ω G L)
    (hB : 50 * B.card ≤ P.card) (hh : 8 * (vacancies P L x).card < P.card)
    (hD : (nonneighbors G l).card ≤ 200 * (vacancies P L x).card) :
    ((vacancies P L x).card + (nonneighbors G l).card) * P.card ≤
      1608 * (indirect P L B l x).card := by
  unfold indirect
  apply many_pairs (m := 201)
  · have hne : x l ∉ vacancies P L x :=
      fun h => (mem_sdiff.mp h).2 (mem_image.mpr ⟨l,mem_univ _,rfl⟩)
    have he : vacancies P L x \ {x l} = vacancies P L x := by
      ext c
      simp only [mem_sdiff,mem_singleton]
      exact and_iff_left_of_imp (fun hc he => hne (he ▸ hc))
    rw [he]
    omega
  · intro e he
    apply exclude hB
    · exact sdiff_subset.trans ((filter_subset _ _).trans (filter_subset _ _))
    exact hd.indirect_choices hx (by simp) hh (mem_sdiff.mp he).1 l

theorem doubleton_count (hd : Dense G P L d) (hx : x ∈ Ω G L)
    (hB : 50 * B.card ≤ P.card) (hh : 8 * (vacancies P L x).card < P.card)
    (hK : K P L x ≤ 17 * (vacancies P L x).card)
    (hD : 200 * (vacancies P L x).card < (nonneighbors G l).card)
    (hpos : 0 < (vacancies P L x).card) :
    ((vacancies P L x).card + (nonneighbors G l).card) * P.card ≤
      32 * (doubleton G P L B l x).card := by
  unfold doubleton
  apply many_pairs (m := 4)
  · have hh' := donors_count P L x (occupied_subset P L x hd.subset
      ((mem_Ω_iff G L x).mp hx).1) {x l}
    rw [card_singleton] at hh'
    have := card_inter_add_card_union (nonneighbors G l) (donors P L x {x l})
    have := card_le_univ (nonneighbors G l ∪ donors P L x {x l})
    omega
  · intro u hu
    apply exclude hB
    · intro z hz
      exact (mem_filter.mp (mem_filter.mp (mem_filter.mp
        (mem_sdiff.mp (mem_erase.mp hz).2).1).1).1).1
    exact hd.doubleton_choices hx (by simp) hh (mem_inter.mp hu).2 l

theorem count (hd : Dense G P L d) (hx : x ∈ Ω G L)
    (hB : 50 * B.card ≤ P.card) (hl : x l ∈ heavy P L)
    (hK : K P L x ≤ 17 * (vacancies P L x).card) :
    ((vacancies P L x).card + (nonneighbors G l).card) * P.card ≤
      26 * P.card * (direct P L B l x).card +
      1608 * (indirect P L B l x).card + 32 * (doubleton G P L B l x).card := by
  by_cases hh : P.card ≤ 8 * (vacancies P L x).card
  · have h₁ : P.card ≤ 10 * (directChoices P L {x l} l x).card :=
      hd.direct_choices x (by simp) hh l
    have h₂ : P.card ≤ 13 * (direct P L B l x).card := by
      have := le_card_sdiff B (directChoices P L {x l} l x)
      unfold direct
      omega
    have hv : (vacancies P L x).card ≤ P.card :=
      card_le_card (sdiff_subset.trans sdiff_subset)
    have hn : (nonneighbors G l).card ≤ P.card := by
      rw [nonneighbors_card]
      have := hd.degree l
      have := hd.small
      omega
    have h₃ : ((vacancies P L x).card + (nonneighbors G l).card) * P.card ≤
        26 * P.card * (direct P L B l x).card := by
      calc
        _ ≤ (26 * (direct P L B l x).card) * P.card := Nat.mul_le_mul_right _ (by omega)
        _ = _ := by ring
    omega
  have hh' := lt_of_not_ge hh
  by_cases hD : (nonneighbors G l).card ≤ 200 * (vacancies P L x).card
  · have := indirect_count hd hx hB hh' hD
    omega
  have hc : 0 < (occupied x ∩ heavy P L).card :=
    card_pos.mpr ⟨x l,mem_inter.mpr ⟨mem_image.mpr ⟨l,mem_univ _,rfl⟩,hl⟩⟩
  have hpos : 0 < (vacancies P L x).card := by unfold K at hK; omega
  have := doubleton_count hd hx hB hh' hK (lt_of_not_ge hD) hpos
  omega

end Endpoint.PaletteHeavy
