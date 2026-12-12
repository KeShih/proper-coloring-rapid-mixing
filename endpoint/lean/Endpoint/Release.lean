import ColoringFiveQuarters.Defs

/-!
# Local counts for releasing a prescribed color

We use a finite palette inside the ambient color type. In particular a palette
can be a range in the naturals. All lists are those after fixing the exterior.
The set of forbidden columns is computed before imposing support constraints.
-/

open Finset ColoringFiveQuarters

namespace Endpoint.Release

variable {V C : Type*} [Fintype V] [DecidableEq V] [DecidableEq C]
  (G : SimpleGraph V) [DecidableRel G.Adj] (P : Finset C) (L : V → Finset C)
  (x : V → C)

def missing (c : C) : Finset V := univ.filter fun v => c ∉ L v

def heavy : Finset C := P.filter fun c => P.card ≤ 2 * (missing L c).card

def light : Finset C := P \ heavy P L

def occupied : Finset C := univ.image x

def vacancies : Finset C := light P L \ occupied x

def excess : ℕ := Fintype.card V - (occupied x).card

def K : ℕ := excess x + (occupied x ∩ heavy P L).card

def users (c : C) : Finset V := univ.filter fun v => x v = c

def singles : Finset V :=
  univ.filter fun v => x v ∈ light P L ∧ (users x (x v)).card = 1

def donors (p : Finset C) : Finset V := (singles P L x).filter fun v => x v ∉ p

def nonneighbors (v : V) : Finset V :=
  (univ.erase v) \ G.neighborFinset v

lemma nonneighbors_card (v : V) :
    (nonneighbors G v).card = Fintype.card V - 1 - G.degree v := by
  have h : G.neighborFinset v ⊆ univ.erase v := by
    intro w hw
    exact mem_erase.mpr ⟨(G.ne_of_adj ((G.mem_neighborFinset v w).mp hw)).symm, mem_univ w⟩
  rw [nonneighbors, card_sdiff_of_subset h, card_erase_of_mem (mem_univ _),
    card_univ, SimpleGraph.card_neighborFinset_eq_degree]

omit [DecidableEq V] in
lemma heavy_incidence :
    (heavy P L).card * P.card ≤ 2 * ∑ v, (P \ L v).card := by
  have hex : ∑ c ∈ P, (missing L c).card = ∑ v, (P \ L v).card := by
    calc
      _ = ∑ c ∈ P, ∑ v, if c ∉ L v then 1 else 0 := by
        simp only [sum_boole, Nat.cast_id, missing]
      _ = _ := by
        rw [sum_comm]
        apply sum_congr rfl
        intro v _
        rw [sum_boole]
        simp [sdiff_eq_filter]
  calc
    _ = ∑ _c ∈ heavy P L, P.card := by simp
    _ ≤ ∑ c ∈ heavy P L, 2 * (missing L c).card :=
      sum_le_sum fun _ hc => (mem_filter.mp hc).2
    _ ≤ ∑ c ∈ P, 2 * (missing L c).card :=
      sum_le_sum_of_subset (filter_subset _ _)
    _ = _ := by rw [← mul_sum, hex]

omit [DecidableEq V] in
lemma row_omissions (d : ℕ)
    (hsize : P.card ≤ Fintype.card V + d)
    (hdeg : ∀ v, Fintype.card V ≤ G.degree v + 1 + d)
    (hlist : ∀ v, L v ⊆ P) (hspare : ∀ v, G.degree v + 2 ≤ (L v).card)
    (v : V) : (P \ L v).card ≤ 2 * d := by
  rw [card_sdiff_of_subset (hlist v)]
  have := hdeg v
  have := hspare v
  omega

omit [DecidableEq V] in
/-- With internal nondegrees and order error bounded by d, there are at
most 9d/2 heavy names. Take d equal to the integer part of 2ηq. -/
theorem heavy_count (d : ℕ)
    (hq : 0 < P.card) (hlower : P.card ≤ Fintype.card V + d)
    (hupper : 8 * Fintype.card V ≤ 9 * P.card)
    (hdeg : ∀ v, Fintype.card V ≤ G.degree v + 1 + d)
    (hlist : ∀ v, L v ⊆ P) (hspare : ∀ v, G.degree v + 2 ≤ (L v).card) :
    2 * (heavy P L).card ≤ 9 * d := by
  have hs := sum_le_card_nsmul (univ : Finset V) (fun v => (P \ L v).card) (2*d)
    (fun v _ => row_omissions G P L d hlower hdeg hlist hspare v)
  rw [card_univ, smul_eq_mul] at hs
  apply Nat.le_of_mul_le_mul_right _ hq
  calc
    _ = 2 * ((heavy P L).card * P.card) := by ring
    _ ≤ 2 * (2 * (Fintype.card V * (2 * d))) :=
      Nat.mul_le_mul_left _ ((heavy_incidence P L).trans (Nat.mul_le_mul_left _ hs))
    _ = 8 * Fintype.card V * d := by ring
    _ ≤ 9 * P.card * d := Nat.mul_le_mul_right _ hupper
    _ = _ := by ring

omit [DecidableEq V] in
lemma occupied_subset (hL : ∀ v, L v ⊆ P) (hx : ∀ v, x v ∈ L v) :
    occupied x ⊆ P := by
  intro c hc
  obtain ⟨v, _, rfl⟩ := mem_image.mp hc
  exact hL v (hx v)

omit [DecidableEq V] in
lemma K_occupied :
    K P L x + (occupied x \ heavy P L).card = Fintype.card V := by
  have h : (occupied x).card ≤ Fintype.card V :=
    card_image_le.trans_eq card_univ
  have := card_sdiff_add_card_inter (occupied x) (heavy P L)
  unfold K excess
  omega

omit [DecidableEq V] in
/-- Vacancy identity in additive form, so that natural subtraction cannot
truncate when there are fewer rows than palette names. -/
theorem K_identity (hL : ∀ v, L v ⊆ P) (hx : ∀ v, x v ∈ L v) :
    K P L x + P.card = Fintype.card V + (heavy P L).card + (vacancies P L x).card := by
  have hsub := occupied_subset P L x hL hx
  have heq : light P L ∩ occupied x = occupied x \ heavy P L := by
    ext c
    simp only [light, mem_inter, mem_sdiff]
    exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨hsub h.1, h.2⟩, h.1⟩⟩
  have hi := card_sdiff_add_card_inter (light P L) (occupied x)
  rw [heq] at hi
  have hl : (light P L).card = P.card - (heavy P L).card :=
    card_sdiff_of_subset (filter_subset _ _)
  have hle : (heavy P L).card ≤ P.card := card_filter_le _ _
  have := K_occupied P L x
  unfold vacancies
  omega

omit [DecidableEq V] in
lemma singles_inj : Set.InjOn x ↑(singles P L x) := by
  intro v hv w _ h
  have hs := (mem_filter.mp hv).2.2
  obtain ⟨u, hu⟩ := card_eq_one.mp hs
  have h₁ : v ∈ users x (x v) := by simp [users]
  have h₂ : w ∈ users x (x v) := by simp [users, h]
  rw [hu, mem_singleton] at h₁ h₂
  exact h₁.trans h₂.symm

omit [DecidableEq V] in
lemma users_sum : ∑ c ∈ occupied x, (users x c).card = Fintype.card V := by
  exact (card_eq_sum_card_fiberwise (f := x) (s := univ) (t := occupied x)
    (fun i hi => mem_image_of_mem _ hi)).symm.trans card_univ

omit [DecidableEq V] in
/-- Every occupied light color contributes two units, either from its
users or from a singleton user together with the singleton indicator. -/
theorem singles_count (hx : occupied x ⊆ P) :
    Fintype.card V ≤ (singles P L x).card + 2 * K P L x := by
  let T := occupied x \ heavy P L
  have hs : T.filter (fun c => (users x c).card = 1) ⊆ (singles P L x).image x := by
    intro c hc
    obtain ⟨ht, h1⟩ := mem_filter.mp hc
    obtain ⟨ho, hn⟩ := mem_sdiff.mp ht
    have hl : c ∈ light P L := mem_sdiff.mpr ⟨hx ho, hn⟩
    obtain ⟨v, _, rfl⟩ := mem_image.mp ho
    exact mem_image.mpr ⟨v, mem_filter.mpr ⟨mem_univ _, hl, h1⟩, rfl⟩
  have hk : 2 * T.card ≤ Fintype.card V + (singles P L x).card := by
    calc
      _ = ∑ _c ∈ T, 2 := by simp [mul_comm]
      _ ≤ ∑ c ∈ T, ((users x c).card + if (users x c).card = 1 then 1 else 0) := by
        apply sum_le_sum
        intro c hc
        obtain ⟨v, _, rfl⟩ := mem_image.mp (mem_sdiff.mp hc).1
        have hpos : 0 < (users x (x v)).card := card_pos.mpr ⟨v, by simp [users]⟩
        split <;> omega
      _ ≤ _ := by
        rw [sum_add_distrib, sum_boole, Nat.cast_id]
        exact Nat.add_le_add ((sum_le_sum_of_subset (sdiff_subset : T ⊆ occupied x)).trans_eq
          (users_sum x)) ((card_le_card hs).trans card_image_le)
  have hw := K_occupied P L x
  change K P L x + T.card = _ at hw
  omega

omit [DecidableEq V] in
lemma filter_singletons (s : Finset V) (hs : s ⊆ singles P L x) (B : Finset C) :
    s.card ≤ (s.filter fun v => x v ∉ B).card + B.card := by
  have hi : (s.filter fun v => x v ∈ B).card ≤ B.card := by
    apply card_le_card_of_injOn x (fun _ h => (mem_filter.mp h).2)
    exact (singles_inj P L x).mono (show ↑(s.filter fun v => x v ∈ B) ⊆
      (singles P L x : Set V) from fun _ h => hs (mem_filter.mp h).1)
  have := card_filter_add_card_filter_not (s := s) (fun v => x v ∈ B)
  omega

omit [DecidableEq V] in
theorem donors_count (hx : occupied x ⊆ P) (p : Finset C) :
    Fintype.card V ≤ (donors P L x p).card + 2 * K P L x + p.card := by
  have := filter_singletons P L x (singles P L x) (Subset.refl _) p
  have := singles_count P L x hx
  unfold donors
  omega

end Endpoint.Release
