import Endpoint.ExploreTreeGeometrySuccess
import Endpoint.ExploreTreeGeometryShadow

/-! # Geometric consequences of a discovery record

Only simultaneously active atoms must have disjoint blocks. This allows the
search alphabet to contain several support labels at any one block.
-/

namespace Endpoint.Explore.GraphTests

open Finset Geometry Real

noncomputable section

variable {V A : Type*} [DecidableEq V] {q : ℕ} (h : GraphTests V A q)

/-- Consistency of the graph data on the active atoms in one coloring. -/
structure Valid (D : Finset A) : Prop where
  block_core : ∀ i ∈ D, h.block i ⊆ h.core
  users_sub : ∀ i ∈ D, h.users i ⊆ h.block i
  island_sub : ∀ i ∈ D, h.island i ⊆ h.block i
  disj : Set.PairwiseDisjoint (D : Set A) h.block

variable [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
  [Fintype A] [DecidableEq A] {D : Finset A} {root : A}
  {r : Log A (GraphStage q)} {b a : ℝ}

/-- Every added atom contains a user of the test that discovered it. -/
theorem found_nonempty (hr : (h.search G).Reached D root r)
    (hroot : (h.users root).Nonempty) :
    ∀ i ∈ r.found, (h.users i).Nonempty := by
  induction hr with
  | root _ => simpa [Search.start] using hroot
  | @step r _ p _ ih =>
    intro i hi
    rcases mem_union.mp hi with h | hi
    · exact ih i h
    have ha := (mem_inter.mp (mem_sdiff.mp ((h.search G).reply_sub D r p hi)).1).1
    exact ((mem_filter.mp ha).2).mono inter_subset_right

theorem found_users (hr : (h.search G).Reached D root r) (hv : h.Valid D) :
    (r.found.biUnion h.users).card = ∑ i ∈ r.found, (h.users i).card := by
  have hin := (hr.included _).2
  exact card_biUnion fun i hi j hj hn => (hv.disj (hin hi) (hin hj) hn).mono
    (hv.users_sub i (hin hi)) (hv.users_sub j (hin hj))

theorem found_islands (hr : (h.search G).Reached D root r) (hv : h.Valid D) :
    Set.PairwiseDisjoint (r.found : Set A) h.island := by
  have hin := (hr.included _).2
  exact fun i hi j hj hn => (hv.disj (hin hi) (hin hj) hn).mono
    (hv.island_sub i (hin hi)) (hv.island_sub j (hin hj))

theorem found_card (hr : (h.search G).Reached D root r)
    (hv : h.Valid D) (hroot : (h.users root).Nonempty) :
    r.found.card ≤ (r.found.biUnion h.users).card := by
  rw [h.found_users G hr hv]
  simpa using sum_le_sum (s := r.found) fun i hi =>
    show 1 ≤ (h.users i).card from card_pos.mpr (h.found_nonempty G hr hroot i hi)

theorem remaining_sub (hr : (h.search G).Reached D root r)
    (hv : h.Valid D) {i : A} (hi : i ∈ r.found) :
    (D \ r.found).biUnion h.users ⊆ h.core \ h.block i := by
  intro v hv'
  obtain ⟨j,hj,hvj⟩ := mem_biUnion.mp hv'
  obtain ⟨hD,hout⟩ := mem_sdiff.mp hj
  have hbj := hv.users_sub j hD hvj
  have hne : i ≠ j := by rintro rfl; exact hout hi
  exact mem_sdiff.mpr ⟨hv.block_core j hD hbj,
    fun hm => disjoint_left.mp (hv.disj ((hr.included _).2 hi) hD hne) hm hbj⟩

/-- In the original coloring, remaining core users have no discovered user
as a neighbor. -/
theorem separated (hr : (h.search G).Reached D root r) (hd : Search.Done r)
    (hv : h.Valid D) {v w : V} (hv' : v ∈ r.found.biUnion h.users)
    (hw : w ∈ (D \ r.found).biUnion h.users) : ¬ G.Adj v w := by
  obtain ⟨i,hi,hvi⟩ := mem_biUnion.mp hv'
  have hs := hr.remaining_empty hd hi (h.tests G _ (i,none)) rfl
  intro hadj
  exact disjoint_left.mp hs (mem_inter.mpr ⟨h.remaining_sub G hr hv hi hw,
    mem_biUnion.mpr ⟨v,hvi,(G.mem_neighborFinset v w).mpr hadj⟩⟩) hw

theorem final_incidence (hr : (h.search G).Reached D root r) (hd : Search.Done r)
    (hv : h.Valid D) {i : A} (hi : i ∈ r.found)
    (hq : 0 < q) {ℓ₀ : ℕ} (hξ : h.ξ ≤ (1/2:ℝ)^ℓ₀)
    (hbd : edges G (h.island i) (h.island i)ᶜ ≤ b * (q : ℝ)^2)
    (hcut : h.Q * (2*b + (1/2:ℝ)^ℓ₀ * (2*ℓ₀ + 4)) ≤ 0.01) :
    edges G ((D \ r.found).biUnion h.users) (h.island i) ≤ 0.01*q := by
  have hs : h.core \ h.block i ⊆ (h.island i)ᶜ := fun _ hm =>
    mem_compl.mpr fun hm' => (mem_sdiff.mp hm).2 (hv.island_sub i ((hr.included _).2 hi) hm')
  refine hr.remaining_incidence G hd hi _ _ _ hq (zero_le_one.trans h.hQ) hξ hbd hs
    (h.remaining_sub G hr hv hi) (some none) (h.tests G _ _) rfl ?_ hcut
  intro ℓ hℓ
  exact ⟨some (some ⟨ℓ,(mem_Ico.mp hℓ).2⟩),h.tests G _ _,rfl⟩

theorem exterior_edges (hr : (h.search G).Reached D root r) (hv : h.Valid D)
    (hroot : (h.users root).Nonempty) (H : Finset V) (hH : Disjoint H h.core)
    (hb : 0 ≤ b) (hbd : ∀ i ∈ D, edges G (h.island i) (h.island i)ᶜ ≤ b * (q : ℝ)^2) :
    edges G H (r.found.biUnion h.island) ≤
      b * (q : ℝ)^2 * (r.found.biUnion h.users).card := by
  have hin := (hr.included _).2
  refine exterior_incidence G H _ r.found h.island hb (h.found_card G hr hv hroot)
    (h.found_islands G hr hv) ?_ (fun i hi => hbd i (hin hi))
  intro i hi
  exact subset_compl_iff_disjoint_right.mpr
    (hH.mono_right ((hv.island_sub i (hin hi)).trans (hv.block_core i (hin hi))))

variable {C : Type*} [DecidableEq C]

/-- The singleton observable for one color label. -/
def leafScore (r : Log A (GraphStage q)) (H : Finset V) (a : ℝ)
    (P : Finset C) (s : V) (c : C) : ℝ :=
  if c ∈ P then leafWeight G H (r.found.biUnion h.users) (r.found.biUnion h.island) q a s
  else 0

omit [Fintype A] [DecidableEq A] in
theorem leafScore_nonneg (r : Log A (GraphStage q)) (H : Finset V) (a : ℝ)
    (P : Finset C) (s : V) (c : C) : 0 ≤ h.leafScore G r H a P s c :=
  ite_nonneg (leafWeight_nonneg _ _ _ _ _ _ _) le_rfl

/-- The score summed over the original colors is precisely the number of
exterior hits to move plus the sum of their island incidences divided by q. -/
theorem leafScore_sum (hr : (h.search G).Reached D root r) (hv : h.Valid D)
    (H : Finset V) (a : ℝ) (P : Finset C) (x : V → C) :
    ∑ s ∈ H, h.leafScore G r H a P s (x s) =
      (((H.filter fun s => x s ∈ P) ∩ leafSet G H (r.found.biUnion h.users)
        (r.found.biUnion h.island) q a).card : ℝ) +
      ∑ i ∈ r.found, edges G (H.filter fun s => x s ∈ P) (h.island i) / q := by
  unfold leafScore
  rw [← sum_filter, user_leafWeight G _ _ _ _ _ _ _ (h.found_islands G hr hv)]

/-- Both marked colors contribute to the exponential moment. -/
theorem leaf_budget [Fintype C] (hr : (h.search G).Reached D root r)
    (hv : h.Valid D) (hroot : (h.users root).Nonempty)
    (H : Finset V) (hH : Disjoint H h.core) (P : Finset C) (hP : P.card ≤ 2)
    (p : V → ℝ) {K : ℝ} (hK : 0 ≤ K) (hp : ∀ s ∈ H, p s ≤ K/q)
    (hq : 0 < q) (ha : 0 < a) (hd : Bounded G q) (hb : 0 ≤ b)
    (hbd : ∀ i ∈ D, edges G (h.island i) (h.island i)ᶜ ≤ b * (q : ℝ)^2) :
    (∑ s ∈ H, ∑ c, p s * (exp (h.leafScore G r H a P s c) - 1)) ≤
      2 * exp 2 * K * (1 + 2*b/a + b) * (↑(∑ i ∈ r.found, (h.users i).card) : ℝ) := by
  have he := h.exterior_edges G hr hv hroot H hH hb hbd
  rw [← h.found_users G hr hv]
  refine le_trans (sum_le_sum ?_) (leaf_exp G H _ _ hq ha hK hd he)
  intro s hs
  let w := leafWeight G H (r.found.biUnion h.users) (r.found.biUnion h.island) q a s
  have hw : 0 ≤ w := leafWeight_nonneg _ _ _ _ _ _ _
  have hid (c : C) : p s * (exp (h.leafScore G r H a P s c) - 1) =
      if c ∈ P then p s * (exp w - 1) else 0 := by
    by_cases hc : c ∈ P <;> simp [leafScore, hc, w]
  simp_rw [hid]
  rw [← sum_filter, filter_mem_eq_inter, univ_inter, sum_const, nsmul_eq_mul, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (sub_nonneg.mpr (one_le_exp hw))
  rw [mul_div_assoc]
  have hP' : (P.card : ℝ) ≤ 2 := by exact_mod_cast hP
  exact (mul_le_mul_of_nonneg_left (hp s hs) (Nat.cast_nonneg _)).trans
    (mul_le_mul_of_nonneg_right hP' (by positivity))

end

end Endpoint.Explore.GraphTests
