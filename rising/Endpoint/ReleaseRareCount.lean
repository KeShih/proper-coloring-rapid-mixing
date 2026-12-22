import Endpoint.ReleaseSwitch

/-!
# The count of one-row switches out of the low-vacancy event

Choose a representative of each occupied light color. At a row v, a neighbor
outside this set is redundant if its color is unlisted or its representative
is also a neighbor of v.
-/

open Finset ColoringFiveQuarters

namespace Endpoint.Release

variable {V C : Type*} [Fintype V] [DecidableEq V] [DecidableEq C]
  (G : SimpleGraph V) [DecidableRel G.Adj] (P : Finset C) (L : V → Finset C)
  (x : V → C) (p : Finset C)

def targets (v : V) : Finset C :=
  avail G L x v \ insert (x v) (vacancies P L x ∪ p)

def extras (a : C → V) : Finset V :=
  univ \ (occupied x \ heavy P L).image a

def redundant (a : C → V) (v : V) : Finset V :=
  (extras P L x a).filter fun u =>
    G.Adj v u ∧ (x u ∉ L v ∨ (x u ∉ heavy P L ∧ G.Adj v (a (x u))))

variable {G P L x p} {d : ℕ}

lemma K_le_extras (P : Finset C) (L : V → Finset C) (x : V → C) (a : C → V) :
    K P L x ≤ (extras P L x a).card := by
  have := K_occupied P L x
  have := card_image_le (s := occupied x \ heavy P L) (f := a)
  rw [extras, card_sdiff_of_subset (subset_univ _), card_univ]
  omega

lemma Dense.row_targets (hd : Dense G P L d) {a : C → V}
    (ha : ∀ u, x (a (x u)) = x u) (p : Finset C) (v : V) :
    (redundant G P L x a v).card ≤
      (targets G P L x p v).card + ((vacancies P L x).card + p.card) := by
  let R := redundant G P L x a v
  let N := G.neighborFinset v
  have hr : R ⊆ N := fun u hu =>
    (G.mem_neighborFinset v u).mpr (mem_filter.mp hu).2.1
  have hb : L v \ avail G L x v ⊆ (N \ R).image x := by
    intro c hc
    obtain ⟨hl, hn⟩ := mem_sdiff.mp hc
    have hocc : ¬∀ u, G.Adj v u → x u ≠ c :=
      fun h => hn (mem_filter.mpr ⟨hl, h⟩)
    push Not at hocc
    obtain ⟨u, hu, rfl⟩ := hocc
    by_cases h : u ∈ R
    · obtain ⟨he, hadj⟩ := (mem_filter.mp h).2.2.resolve_left (not_not.mpr hl)
      refine mem_image.mpr ⟨a (x u), mem_sdiff.mpr
        ⟨(G.mem_neighborFinset v _).mpr hadj, ?_⟩, ha u⟩
      intro hh
      exact (mem_sdiff.mp (mem_filter.mp hh).1).2
        (mem_image_of_mem a (mem_sdiff.mpr ⟨mem_image_of_mem x (mem_univ _), he⟩))
    · exact mem_image.mpr ⟨u, mem_sdiff.mpr ⟨(G.mem_neighborFinset v _).mpr hu, h⟩, rfl⟩
  have hb' := (card_le_card hb).trans card_image_le
  have hdeg : (N \ R).card + R.card = G.degree v :=
    (card_sdiff_add_card_eq_card hr).trans (G.card_neighborFinset_eq_degree v)
  have := hd.spare v
  have := le_card_sdiff (avail G L x v) (L v)
  have := card_union_le (vacancies P L x) p
  have := card_insert_le (x v) (vacancies P L x ∪ p)
  have := le_card_sdiff (insert (x v) (vacancies P L x ∪ p)) (avail G L x v)
  change R.card ≤ _
  unfold targets
  omega

lemma Dense.rare_donors (hd : Dense G P L d) (hx : x ∈ Ω G L)
    (hp : p.card ≤ 2) (hh : 16 * (vacancies P L x).card ≤ K P L x) :
    9 * P.card ≤ 10 * (donors P L x p).card := by
  have := hd.K_bound hx
  have := donors_count P L x (occupied_subset P L x hd.subset
    ((mem_Ω_iff G L x).mp hx).1) p
  have := hd.lower
  have := hd.small
  have := hd.large
  omega

lemma Dense.redundant_column (hd : Dense G P L d) (hp : 9 * P.card ≤ 10 * (donors P L x p).card)
    {a : C → V} {u : V} (hu : u ∈ extras P L x a) :
    P.card ≤ 3 * ((donors P L x p).filter fun v => u ∈ redundant G P L x a v).card := by
  let A := donors P L x p
  let B := A ∩ G.neighborFinset u
  change 9 * P.card ≤ 10 * A.card at hp
  have hB : A.card ≤ B.card + (1+d) := by
    have := card_inter_add_card_union A (G.neighborFinset u)
    have := card_le_univ (A ∪ G.neighborFinset u)
    have := hd.degree u
    have := G.card_neighborFinset_eq_degree u
    unfold B
    omega
  have := hd.large
  have := hd.small
  have := hd.upper
  by_cases h : x u ∈ heavy P L
  · have hs : B ∩ missing L (x u) ⊆
        A.filter fun v => u ∈ redundant G P L x a v := by
      intro v hv
      obtain ⟨hv, hm⟩ := mem_inter.mp hv
      obtain ⟨hv, hn⟩ := mem_inter.mp hv
      exact mem_filter.mpr ⟨hv, mem_filter.mpr ⟨hu,
        ((G.mem_neighborFinset _ _).mp hn).symm, Or.inl (mem_filter.mp hm).2⟩⟩
    have := (mem_filter.mp h).2
    have := card_inter_add_card_union B (missing L (x u))
    have := card_le_univ (B ∪ missing L (x u))
    have := card_le_card hs
    change P.card ≤ 3 * (A.filter fun v => u ∈ redundant G P L x a v).card
    omega
  · have hs : B ∩ G.neighborFinset (a (x u)) ⊆
        A.filter fun v => u ∈ redundant G P L x a v := by
      intro v hv
      obtain ⟨hv, hm⟩ := mem_inter.mp hv
      obtain ⟨hv, hn⟩ := mem_inter.mp hv
      exact mem_filter.mpr ⟨hv, mem_filter.mpr ⟨hu,
        ((G.mem_neighborFinset _ _).mp hn).symm, Or.inr
          ⟨h, ((G.mem_neighborFinset _ _).mp hm).symm⟩⟩⟩
    have := card_inter_add_card_union B (G.neighborFinset (a (x u)))
    have := card_le_univ (B ∪ G.neighborFinset (a (x u)))
    have := hd.degree (a (x u))
    have := G.card_neighborFinset_eq_degree (a (x u))
    have := card_le_card hs
    change P.card ≤ 3 * (A.filter fun v => u ∈ redundant G P L x a v).card
    omega

def moves (G : SimpleGraph V) [DecidableRel G.Adj] (P : Finset C) (L : V → Finset C)
    (x : V → C) (p : Finset C) : Finset (Σ _v : V, C) :=
  (donors P L x p).sigma (targets G P L x p)

lemma Dense.total_redundant (hd : Dense G P L d) (hx : x ∈ Ω G L)
    (hp : p.card ≤ 2) (hh : 16 * (vacancies P L x).card ≤ K P L x) (a : C → V) :
    P.card * K P L x ≤ 3 * ∑ v ∈ donors P L x p, (redundant G P L x a v).card := by
  let A := donors P L x p
  let B := extras P L x a
  let R := redundant G P L x a
  have heq : (∑ u ∈ B, (A.filter fun v => u ∈ R v).card) = ∑ v ∈ A, (R v).card := by
    calc
      _ = ∑ u ∈ B, ∑ v ∈ A, if u ∈ R v then 1 else 0 := by
        simp only [sum_boole, Nat.cast_id]
      _ = _ := by
        rw [sum_comm]
        apply sum_congr rfl
        intro v _
        have he : (B.filter fun u => u ∈ R v) = R v := by
          ext u
          rw [mem_filter]
          exact ⟨And.right, fun hh => ⟨(mem_filter.mp hh).1, hh⟩⟩
        rw [sum_boole, he, Nat.cast_id]
  calc
    _ ≤ P.card * B.card := Nat.mul_le_mul_left _ (K_le_extras P L x a)
    _ = ∑ _u ∈ B, P.card := by simp [mul_comm]
    _ ≤ ∑ u ∈ B, 3 * (A.filter fun v => u ∈ R v).card :=
      sum_le_sum fun _ hu => hd.redundant_column (hd.rare_donors hx hp hh) hu
    _ = _ := by rw [← mul_sum, heq]

theorem Dense.moves_lower (hd : Dense G P L d) (hx : x ∈ Ω G L)
    (hp : p.card ≤ 2) (hh : 16 * (vacancies P L x).card ≤ K P L x)
    (hp' : 8 * ((vacancies P L x).card + p.card) ≤ K P L x) :
    P.card * K P L x ≤ 8 * (moves G P L x p).card := by
  have hq := hd.large
  have hs := hd.small
  have hl := hd.lower
  have hu := hd.upper
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  let a := Function.invFun x
  have ha : ∀ v, x (a (x v)) = x v := fun v => Function.invFun_eq ⟨v, rfl⟩
  have ht := hd.total_redundant hx hp hh a
  have hr := sum_le_sum (s := donors P L x p) (fun v _ => hd.row_targets ha p v)
  rw [sum_add_distrib, sum_const, smul_eq_mul] at hr
  have hsize : 8 * (donors P L x p).card ≤ 9 * P.card := by
    have := card_le_univ (donors P L x p)
    omega
  have hb := Nat.mul_le_mul hsize hp'
  rw [moves, card_sigma]
  linarith only [ht, hr, hb, Nat.zero_le (P.card * K P L x)]

end Endpoint.Release
