import Potts.Rotor.Repair
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! # The repair bound `N_k ≤ K N_{k-1}` (COUNT.md (3), note 03 §2.4)

`level G L k` is the set of hard partial colorings with exactly `k`
blanks, `zset G L J` those whose blank set is exactly `J` (in bijection
with the proper `L`-colorings of `G - J`, so `Zpart G L J = Z₀(G - J)`).

If `G` is hard colorable with degree lists, every state with a blank `r`
is decoded from a state with one blank fewer and a record `(w, j)`: a walk
of the rotor family of the component of `r` and a stopping index. There
are at most `n · (2n+1) · 4n ≤ K = 100 (n+1)^6` records, so
`N_{k+1} ≤ K N_k`, and `Z₀(G - J) ≤ K^{|J|} Z₀(G)`.
-/

open Finset

set_option linter.unusedSectionVars false

namespace Potts.Rotor

variable {V : Type*} [Fintype V] [DecidableEq V] {C : Type*} [DecidableEq C]

/-- All states respecting the lists (blank or list color at each vertex). -/
def partials (L : V → Finset C) : Finset (V → Option C) :=
  Fintype.piFinset (fun v => Finset.insertNone (L v))

theorem mem_partials {L : V → Finset C} {x : V → Option C} :
    x ∈ partials L ↔ ∀ v k, x v = some k → k ∈ L v := by
  simp only [partials, Fintype.mem_piFinset, Finset.mem_insertNone]
  constructor
  · intro h v k hk
    exact h v k (by simp [hk])
  · intro h v k hk
    exact h v k (Option.mem_def.mp hk)

section Defs

variable (G : SimpleGraph V) [DecidableRel G.Adj] (L : V → Finset C)

/-- Hard partial colorings with exactly `k` blanks. -/
noncomputable def level (k : ℕ) : Finset (V → Option C) := by
  classical exact (partials L).filter (fun x => HardP G L x ∧ (blanksOf x).card = k)

/-- Hard partial colorings with blank set exactly `J`. -/
noncomputable def zset (J : Finset V) : Finset (V → Option C) := by
  classical exact (partials L).filter (fun x => HardP G L x ∧ blanksOf x = J)

/-- `Z₀(G - J)`: the number of hard partial colorings with blank set `J`. -/
noncomputable def Zpart (J : Finset V) : ℕ := (zset G L J).card

end Defs

/-- The repair constant `K = 100 (n+1)^6`. -/
def rotorK (n : ℕ) : ℕ := 100 * (n + 1) ^ 6

variable {G : SimpleGraph V} [DecidableRel G.Adj] {L : V → Finset C}

theorem mem_level {k : ℕ} {x : V → Option C} :
    x ∈ level G L k ↔ HardP G L x ∧ (blanksOf x).card = k := by
  classical
  unfold level
  rw [mem_filter, mem_partials]
  exact ⟨fun h => h.2, fun h => ⟨h.1.1, h⟩⟩

theorem mem_zset {J : Finset V} {x : V → Option C} :
    x ∈ zset G L J ↔ HardP G L x ∧ blanksOf x = J := by
  classical
  unfold zset
  rw [mem_filter, mem_partials]
  exact ⟨fun h => h.2, fun h => ⟨h.1.1, h⟩⟩

theorem degList_univ (hd : ∀ v, G.degree v ≤ (L v).card) : DegList G univ L := by
  intro v _
  have : nbr G univ v = G.neighborFinset v := by
    ext u; simp [nbr]
  rw [this, G.card_neighborFinset_eq_degree]
  exact hd v

variable (G) in
/-- Repair records of the root `r`: a rotor walk and a stopping index. -/
noncomputable def records (r : V) : Finset (List V × ℕ) :=
  (rotorWalks G (comp G r) r).toFinset ×ˢ range (4 * Fintype.card V)

theorem card_records_le (r : V) :
    (records G r).card ≤ (2 * Fintype.card V + 1) * (4 * Fintype.card V) := by
  unfold records
  rw [card_product, card_range]
  apply Nat.mul_le_mul_right
  calc (rotorWalks G (comp G r) r).toFinset.card ≤ (rotorWalks G (comp G r) r).length :=
        List.toFinset_card_le _
    _ ≤ 2 * (comp G r).card + 1 := rotorWalks_length_le (connIn_comp r) (self_mem_comp r)
    _ ≤ 2 * Fintype.card V + 1 := by have := card_le_univ (comp G r); omega

theorem rotorK_bound (n : ℕ) : n * ((2 * n + 1) * (4 * n)) ≤ rotorK n := by
  unfold rotorK
  have h1 : n * ((2 * n + 1) * (4 * n)) ≤ (n + 1) * ((2 * (n + 1)) * (4 * (n + 1))) :=
    Nat.mul_le_mul (by omega) (Nat.mul_le_mul (by omega) (by omega))
  have h2 : (n + 1) * ((2 * (n + 1)) * (4 * (n + 1))) = 8 * (n + 1) ^ 3 := by ring
  have h3 : (n + 1) ^ 3 ≤ (n + 1) ^ 6 := Nat.pow_le_pow_right (by omega) (by omega)
  omega

theorem records_le_K (r : V) : (records G r).card ≤ rotorK (Fintype.card V) := by
  have h := card_records_le (G := G) r
  have hr : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨r⟩
  have := rotorK_bound (Fintype.card V)
  have h2 : (2 * Fintype.card V + 1) * (4 * Fintype.card V) ≤
      Fintype.card V * ((2 * Fintype.card V + 1) * (4 * Fintype.card V)) :=
    Nat.le_mul_of_pos_left _ hr
  omega

theorem card_allRecords_le :
    (univ.biUnion (records G)).card ≤ rotorK (Fintype.card V) := by
  calc (univ.biUnion (records G)).card ≤ ∑ r, (records G r).card := card_biUnion_le
    _ ≤ ∑ _r : V, (2 * Fintype.card V + 1) * (4 * Fintype.card V) :=
        sum_le_sum fun r _ => card_records_le r
    _ = Fintype.card V * ((2 * Fintype.card V + 1) * (4 * Fintype.card V)) := by
        rw [sum_const, card_univ, smul_eq_mul]
    _ ≤ rotorK (Fintype.card V) := rotorK_bound _

/-- Every state with blank `r` is decoded from a state with blank set one
smaller and a record of `r`. -/
theorem exists_record (hd : ∀ v, G.degree v ≤ (L v).card) (hcol : Colorable G univ L)
    {x : V → Option C} (hx : HardP G L x) {r : V} (hr : x r = none) :
    ∃ y, HardP G L y ∧ blanksOf y = (blanksOf x).erase r ∧
      ∃ p ∈ records G r, decode y p.1 p.2 = x := by
  obtain ⟨w, hw, j, hj, y, hy, hby, hdec⟩ := rotor_repair (degList_univ hd) hcol hx hr
  refine ⟨y, hy, hby, (w, j), ?_, hdec⟩
  unfold records
  refine mem_product.mpr ⟨List.mem_toFinset.mpr hw, mem_range.mpr ?_⟩
  have h1 := (rotorWalks_walk (connIn_comp r) (self_mem_comp r) w hw).2
  have h2 := card_le_univ (comp G r)
  simp only
  omega

/-- **Repair bound** `N_{k+1} ≤ K N_k`, for every `k`. -/
theorem level_succ_le (hd : ∀ v, G.degree v ≤ (L v).card) (hcol : Colorable G univ L) (k : ℕ) :
    (level G L (k + 1)).card ≤ rotorK (Fintype.card V) * (level G L k).card := by
  classical
  have hsub : level G L (k + 1) ⊆ (level G L k ×ˢ univ.biUnion (records G)).image
      (fun p => decode p.1 p.2.1 p.2.2) := by
    intro x hx
    obtain ⟨hxh, hxc⟩ := mem_level.mp hx
    obtain ⟨r, hr⟩ : (blanksOf x).Nonempty := card_pos.mp (by omega)
    obtain ⟨y, hy, hby, p, hp, hdec⟩ := exists_record hd hcol hxh (mem_blanksOf.mp hr)
    refine mem_image.mpr ⟨(y, p), mem_product.mpr ⟨mem_level.mpr ⟨hy, ?_⟩,
      mem_biUnion.mpr ⟨r, mem_univ _, hp⟩⟩, hdec⟩
    rw [hby, card_erase_of_mem hr, hxc]
    rfl
  have h1 := (card_le_card hsub).trans card_image_le
  rw [card_product] at h1
  have h2 := card_allRecords_le (G := G)
  calc (level G L (k + 1)).card ≤ (level G L k).card * (univ.biUnion (records G)).card := h1
    _ ≤ (level G L k).card * rotorK (Fintype.card V) := Nat.mul_le_mul_left _ h2
    _ = _ := Nat.mul_comm _ _

/-- **Repair bound** `N_k ≤ K N_{k-1}` for `1 ≤ k`. -/
theorem level_le (hd : ∀ v, G.degree v ≤ (L v).card) (hcol : Colorable G univ L) {k : ℕ}
    (hk : 1 ≤ k) : (level G L k).card ≤ rotorK (Fintype.card V) * (level G L (k - 1)).card := by
  obtain ⟨k, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  simpa using level_succ_le hd hcol k

/-- `Z₀(G - J) ≤ K^{|J|} Z₀(G)`. -/
theorem zpart_le (hd : ∀ v, G.degree v ≤ (L v).card) (hcol : Colorable G univ L)
    (J : Finset V) : Zpart G L J ≤ rotorK (Fintype.card V) ^ J.card * Zpart G L ∅ := by
  classical
  set K := rotorK (Fintype.card V)
  suffices h : ∀ n, ∀ J : Finset V, J.card = n → Zpart G L J ≤ K ^ n * Zpart G L ∅ from
    h _ J rfl
  intro n
  induction n with
  | zero =>
    intro J hJ
    rw [card_eq_zero.mp hJ]
    simp
  | succ n ih =>
    intro J hJ
    obtain ⟨r, hr⟩ : J.Nonempty := card_pos.mp (by omega)
    have hsub : zset G L J ⊆ (zset G L (J.erase r) ×ˢ records G r).image
        (fun p => decode p.1 p.2.1 p.2.2) := by
      intro x hx
      obtain ⟨hxh, hxb⟩ := mem_zset.mp hx
      have hxr : x r = none := mem_blanksOf.mp (hxb ▸ hr)
      obtain ⟨y, hy, hby, p, hp, hdec⟩ := exists_record hd hcol hxh hxr
      exact mem_image.mpr ⟨(y, p), mem_product.mpr ⟨mem_zset.mpr ⟨hy, by rw [hby, hxb]⟩, hp⟩,
        hdec⟩
    have h1 := (card_le_card hsub).trans card_image_le
    rw [card_product] at h1
    have h2 := ih (J.erase r) (by rw [card_erase_of_mem hr, hJ]; rfl)
    have h3 := records_le_K (G := G) r
    unfold Zpart at h2 ⊢
    calc (zset G L J).card ≤ (zset G L (J.erase r)).card * (records G r).card := h1
      _ ≤ (K ^ n * (zset G L ∅).card) * K := Nat.mul_le_mul h2 h3
      _ = K ^ (n + 1) * (zset G L ∅).card := by rw [pow_succ]; ring

end Potts.Rotor
