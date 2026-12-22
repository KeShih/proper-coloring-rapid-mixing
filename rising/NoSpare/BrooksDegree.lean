import ColoringFiveQuarters.Consequences
import Mathlib.Combinatorics.SimpleGraph.Clique

/-! # Local degree counts for bounded Brooks repairs

If the colors on a neighborhood cover a set as large as the neighborhood,
they occur exactly once. Applying this after omitting one specified neighbor
accounts for both private blanks and a repeated color on a Kempe path.
-/

open Finset

namespace NoSpare.Brooks

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {x : V → ℕ} {q a b : ℕ} {v s i j : V}

omit [Fintype V] [DecidableEq V] in
private theorem exact_cover {S : Finset V} {T : Finset ℕ} (hle : S.card ≤ T.card)
    (h : ∀ c ∈ T, ∃ u ∈ S, x u = c) :
    (∀ u ∈ S, x u ∈ T) ∧ Set.InjOn x S := by
  have hsub : T ⊆ S.image x := fun c hc => mem_image.mpr (h c hc)
  have he : T = S.image x :=
    eq_of_subset_of_card_le hsub (card_image_le.trans hle)
  refine ⟨fun u hu => he.symm ▸ mem_image_of_mem x hu, card_image_iff.mp ?_⟩
  exact le_antisymm card_image_le (hle.trans (card_le_card hsub))

omit [DecidableEq V] in
/-- Every color at a saturated blank occurs at a unique neighbor. -/
theorem full_neighbors (hd : G.degree v ≤ q)
    (h : ∀ c < q, ∃ u, G.Adj v u ∧ x u = c) :
    (∀ i, G.Adj v i → x i < q) ∧
      ∀ i j, G.Adj v i → G.Adj v j → x i = x j → i = j := by
  have hle : (G.neighborFinset v).card ≤ (range q).card := by simpa using hd
  obtain ⟨hcol, hinj⟩ := exact_cover (x := x) hle (by simpa using h)
  exact ⟨fun i hi => mem_range.mp (hcol i ((G.mem_neighborFinset v i).mpr hi)),
    fun i j hi hj => hinj ((G.mem_neighborFinset v i).mpr hi) ((G.mem_neighborFinset v j).mpr hj)⟩

private theorem almost_cover (hd : G.degree v ≤ q) (ha : a < q) (hs : G.Adj v s)
    (h : ∀ c < q, c ≠ a → ∃ u, G.Adj v u ∧ u ≠ s ∧ x u = c) :
    (∀ u, G.Adj v u → u ≠ s → x u < q) ∧
      ∀ u w, G.Adj v u → G.Adj v w → u ≠ s → w ≠ s → x u = x w → u = w := by
  have hle : ((G.neighborFinset v).erase s).card ≤ ((range q).erase a).card := by
    rw [card_erase_of_mem ((G.mem_neighborFinset v s).mpr hs),
      card_erase_of_mem (mem_range.mpr ha), G.card_neighborFinset_eq_degree, card_range]
    exact Nat.sub_le_sub_right hd _
  obtain ⟨hc, hi⟩ := exact_cover (x := x) hle (by
    intro c hca
    obtain ⟨hn, hcq⟩ := mem_erase.mp hca
    obtain ⟨u, hu, hne, he⟩ := h c (mem_range.mp hcq) hn
    exact ⟨u, mem_erase.mpr ⟨hne, (G.mem_neighborFinset v u).mpr hu⟩, he⟩)
  have hm {u} (hu : G.Adj v u) (hne : u ≠ s) :
      u ∈ (G.neighborFinset v).erase s := mem_erase.mpr ⟨hne, (G.mem_neighborFinset v u).mpr hu⟩
  exact ⟨fun u hu hn => mem_range.mp (mem_erase.mp (hc u (hm hu hn))).2,
    fun _ _ hu hw hn hn' => hi (hm hu hn) (hm hw hn')⟩

/-- A terminal with a blank neighbor and no spare public choice sees
each other color once. -/
theorem unique_neighbor (hd : G.degree v ≤ q) (ha : a < q)
    (h : ∀ c < q, c ≠ a → ∃ u, G.Adj v u ∧ x u = c)
    (hs : G.Adj v s) (hxs : q ≤ x s) :
    ∀ i j, G.Adj v i → G.Adj v j → x i = x j → i = j := by
  obtain ⟨hc, hi⟩ := almost_cover (x := x) hd ha hs (by
    intro c hq hn
    obtain ⟨u, hu, he⟩ := h c hq hn
    exact ⟨u, hu, fun h' => by subst u; omega, he⟩)
  intro i j hvi hvj he
  by_cases is : i = s
  · by_contra hij
    have := hc j hvj (fun js => hij (is.trans js.symm))
    subst i
    omega
  by_cases js : j = s
  · have := hc i hvi is
    subst j
    omega
  exact hi i j hvi hvj is js he

/-- Two occurrences of the opposite color on a rigid path exhaust all
possible repetitions in this neighborhood. -/
theorem rigid_bound (hd : G.degree v ≤ q) (ha : a < q) (_hb : b < q) (_hab : a ≠ b)
    (h : ∀ c < q, c ≠ a → c ≠ b → ∃ u, G.Adj v u ∧ x u = c)
    (hi : G.Adj v i) (hj : G.Adj v j) (hij : i ≠ j) (hxi : x i = b) (hxj : x j = b) :
    ∀ u w, G.Adj v u → G.Adj v w → x u = x w →
      u = w ∨ ((u = i ∧ w = j) ∨ (u = j ∧ w = i)) := by
  have hinj := (almost_cover (x := x) hd ha hi (by
    intro c hq hn
    by_cases hcb : c = b
    · exact ⟨j, hj, hij.symm, hxj.trans hcb.symm⟩
    obtain ⟨u, hu, he⟩ := h c hq hn hcb
    exact ⟨u, hu, fun e => by subst u; exact hcb (he.symm.trans hxi), he⟩)).2
  intro u w hu hw he
  by_cases hui : u = i
  · subst u
    by_cases hwi : w = i
    · exact .inl hwi.symm
    exact .inr (.inl ⟨rfl, hinj w j hw hj hwi hij.symm (he.symm.trans (hxi.trans hxj.symm))⟩)
  by_cases hwi : w = i
  · subst w
    exact .inr (.inr ⟨hinj u j hu hj hui hij.symm (he.trans (hxi.trans hxj.symm)), rfl⟩)
  exact .inl (hinj u w hu hw hui hwi he)

/-- A saturated neighborhood contains a nonedge if there is no forbidden clique. -/
theorem no_clique_pair (hcl : G.CliqueFree (q + 1))
    (h : ∀ c < q, ∃ u, G.Adj v u ∧ x u = c) :
    ∃ i j, G.Adj v i ∧ G.Adj v j ∧ i ≠ j ∧ ¬ G.Adj i j := by
  have hsub : range q ⊆ (G.neighborFinset v).image x := by
    intro c hc
    obtain ⟨u, hu, he⟩ := h c (mem_range.mp hc)
    exact mem_image.mpr ⟨u, (G.mem_neighborFinset v u).mpr hu, he⟩
  have hcard : q ≤ (G.neighborFinset v).card := by
    simpa only [card_range] using (card_le_card hsub).trans card_image_le
  obtain ⟨S, hs, hsize⟩ := exists_subset_card_eq hcard
  have hN {i} (hi : i ∈ S) := (G.mem_neighborFinset v i).mp (hs hi)
  by_contra! hpair
  apply hcl (insert v S)
  refine ⟨?_, by rw [card_insert_of_notMem (fun hv => (hN hv).ne rfl), hsize]⟩
  intro i hi j hj hij
  rcases mem_insert.mp hi with ieq | hiS
  · subst i
    rcases mem_insert.mp hj with rfl | hjS
    · exact (hij rfl).elim
    · exact hN hjS
  rcases mem_insert.mp hj with jeq | hjS
  · subst j
    exact (hN hiS).symm
  · exact hpair i j (hN hiS) (hN hjS) hij

end NoSpare.Brooks
