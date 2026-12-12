import Endpoint.Release

/-! Candidate counting for the three local release moves. -/

namespace Endpoint.Release

open Finset ColoringFiveQuarters

variable {V C : Type*} [Fintype V] [DecidableEq V] [DecidableEq C]
  (G : SimpleGraph V) [DecidableRel G.Adj] (P : Finset C) (L : V → Finset C)
  (x : V → C) (p : Finset C)

/-- Integer form of the dense island conditions. -/
structure Dense (d : ℕ) : Prop where
  large : 1000 ≤ P.card
  small : 1000 * d ≤ P.card
  lower : P.card ≤ Fintype.card V + d
  upper : Fintype.card V ≤ P.card + d
  degree : ∀ v, Fintype.card V ≤ G.degree v + 1 + d
  subset : ∀ v, L v ⊆ P
  spare : ∀ v, G.degree v + 2 ≤ (L v).card

variable {G P L x p} {d : ℕ}

omit [DecidableEq V] in
lemma Dense.row (hd : Dense G P L d) (v : V) : (P \ L v).card ≤ 2*d :=
  row_omissions G P L d hd.lower hd.degree hd.subset hd.spare v

lemma Dense.K_bound (hd : Dense G P L d) (hx : x ∈ Ω G L) :
    2 * K P L x ≤ 2 * (vacancies P L x).card + 11*d := by
  have hl := hd.large
  have hu := hd.upper
  have hs := hd.small
  have := heavy_count G P L d (by omega) hd.lower (by omega) hd.degree hd.subset hd.spare
  have := K_identity P L x hd.subset ((mem_Ω_iff G L x).mp hx).1
  omega

lemma Dense.donor_supply (hd : Dense G P L d) (hx : x ∈ Ω G L)
    (hp : p.card ≤ 2) (hh : 8 * (vacancies P L x).card < P.card) :
    7 * P.card ≤ 10 * (donors P L x p).card := by
  have := hd.K_bound hx
  have := donors_count P L x (occupied_subset P L x hd.subset
    ((mem_Ω_iff G L x).mp hx).1) p
  have := hd.lower
  have := hd.small
  have := hd.large
  omega

omit [DecidableEq V] in
lemma Dense.direct_choices (hd : Dense G P L d) (x : V → C) (hp : p.card ≤ 2)
    (hh : P.card ≤ 8 * (vacancies P L x).card) (v : V) :
    P.card ≤ 10 * (((vacancies P L x \ p) ∩ L v).card) := by
  have h := card_le_card (show (vacancies P L x \ p) \ L v ⊆ P \ L v by
    intro c hc
    have hm := mem_sdiff.mp hc
    exact mem_sdiff.mpr ⟨(mem_sdiff.mp (mem_sdiff.mp (mem_sdiff.mp hm.1).1).1).1, hm.2⟩)
  have := card_sdiff_add_card_inter (vacancies P L x \ p) (L v)
  have := le_card_sdiff p (vacancies P L x)
  have := hd.row v
  have := hd.large
  have := hd.small
  omega

omit [DecidableEq V] in
lemma light_missing {c : C} (hc : c ∈ light P L) :
    2 * (missing L c).card < P.card := by
  obtain ⟨hc, h⟩ := mem_sdiff.mp hc
  exact lt_of_not_ge (fun hh => h (mem_filter.mpr ⟨hc, hh⟩))

lemma Dense.donor_omissions (hd : Dense G P L d) (hx : x ∈ Ω G L)
    (s : Finset V) (hs : s ⊆ singles P L x) (v : V) :
    s.card ≤ (s.filter fun z => x z ∈ L v).card + 2 * d := by
  have h := filter_singletons P L x s hs (P \ L v)
  have heq : (s.filter fun z => x z ∉ P \ L v) = (s.filter fun z => x z ∈ L v) := by
    ext z
    have hz := hd.subset z (((mem_Ω_iff G L x).mp hx).1 z)
    simp [hz]
  rw [heq] at h
  exact h.trans (Nat.add_le_add_left (hd.row v) _)

lemma Dense.indirect_choices (hd : Dense G P L d) (hx : x ∈ Ω G L)
    (hp : p.card ≤ 2) (hh : 8 * (vacancies P L x).card < P.card)
    {e : C} (he : e ∈ vacancies P L x) (v : V) :
    P.card ≤ 6 * (((donors P L x p).filter fun z => x z ∈ L v) \ missing L e).card := by
  have := hd.donor_supply hx hp hh
  have := hd.donor_omissions hx (donors P L x p) (filter_subset _ _) v
  have := light_missing (mem_sdiff.mp he).1
  have := hd.small
  have := le_card_sdiff (missing L e) ((donors P L x p).filter fun z => x z ∈ L v)
  omega

theorem nonneighbor_choices (hx : occupied x ⊆ P) (hp : p.card ≤ 2)
    (hK : K P L x < 16 * ((vacancies P L x).card + 1))
    (v : V) (hD : 1000 < (nonneighbors G v).card)
    (hh : 200 * (vacancies P L x).card < (nonneighbors G v).card) :
    (nonneighbors G v).card ≤ 2 * (nonneighbors G v ∩ donors P L x p).card := by
  have hd := donors_count P L x hx p
  have := card_inter_add_card_union (nonneighbors G v) (donors P L x p)
  have := card_le_univ (nonneighbors G v ∪ donors P L x p)
  omega

theorem Dense.doubleton_choices (hd : Dense G P L d) (hx : x ∈ Ω G L)
    (hp : p.card ≤ 2) (hh : 8 * (vacancies P L x).card < P.card)
    {u : V} (hu : u ∈ donors P L x p) (v : V) :
    P.card ≤ 6 * (((((donors P L x p).filter fun z => x z ∈ L v).filter
      fun z => x z ∈ L u) \ missing L (x u)).erase u).card := by
  let A := (donors P L x p).filter fun z => x z ∈ L v
  let B := A.filter fun z => x z ∈ L u
  have hA : (donors P L x p).card ≤ A.card + 2*d :=
    hd.donor_omissions hx _ (filter_subset _ _) v
  have hB : A.card ≤ B.card + 2*d :=
    hd.donor_omissions hx _ ((filter_subset _ _).trans (filter_subset _ _)) u
  have := hd.donor_supply hx hp hh
  have := light_missing (show x u ∈ light P L from (mem_filter.mp (mem_filter.mp hu).1).2.1)
  have := le_card_sdiff (missing L (x u)) B
  have := hd.small
  have := hd.large
  change P.card ≤ 6 * ((B \ missing L (x u)).erase u).card
  rw [card_erase_eq_ite]
  split <;> omega

end Endpoint.Release
