import Endpoint.Cubes
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-! # Summing the spare of an actual active tree over color triples -/

open Finset ColoringFiveQuarters

namespace Endpoint.Pinning

variable {p Q : Finset ℕ}

lemma triples_eq_image (hp : p ⊆ Q) (h2 : p.card = 2) :
    ((Q.powersetCard 3).filter fun T => p ⊆ T) = (Q \ p).image (fun i => insert i p) := by
  ext T
  rw [mem_filter, mem_powersetCard, mem_image]
  constructor
  · rintro ⟨⟨ht,h3⟩, hpt⟩
    have h : (T \ p).card = 1 := by rw [card_sdiff_of_subset hpt,h3,h2]
    obtain ⟨c,hc⟩ := card_eq_one.mp h
    have hcp := mem_sdiff.mp (show c ∈ T \ p by simp [hc])
    refine ⟨c,mem_sdiff.mpr ⟨ht hcp.1,hcp.2⟩,?_⟩
    exact eq_of_subset_of_card_le (insert_subset hcp.1 hpt)
      (by rw [card_insert_of_notMem hcp.2,h2,h3])
  · rintro ⟨c,hc,rfl⟩
    obtain ⟨hc,hcp⟩ := mem_sdiff.mp hc
    exact ⟨⟨insert_subset hc hp, by rw [card_insert_of_notMem hcp,h2]⟩,subset_insert _ _⟩

private lemma insert_pair_inj (p Q : Finset ℕ) :
    Set.InjOn (fun i => insert i p) ↑(Q \ p) := by
  intro i hi j _ he
  change insert i p = insert j p at he
  have h : i ∈ insert j p := by rw [← he]; exact mem_insert_self _ _
  exact (mem_insert.mp h).resolve_right (mem_sdiff.mp hi).2

lemma card_triples (hp : p ⊆ Q) (h2 : p.card = 2) :
    (((Q.powersetCard 3).filter fun T => p ⊆ T).card : ℝ) = (Q.card : ℝ) - 2 := by
  rw [triples_eq_image hp h2,card_image_of_injOn (insert_pair_inj p Q),
    card_sdiff_of_subset hp,Nat.cast_sub (card_le_card hp),h2]
  norm_num

private lemma sum_color_triples (hp : p ⊆ Q) (h2 : p.card = 2) {c : ℕ} (hc : c ∈ Q) :
    (∑ T ∈ Q.powersetCard 3 with p ⊆ T, if c ∈ T then (1 : ℝ) else 0) =
      1 + ((Q.card : ℝ) - 3) * (if c ∈ p then 1 else 0) := by
  by_cases hcp : c ∈ p
  · have hh : ∀ T ∈ (Q.powersetCard 3).filter (fun T => p ⊆ T),
        (if c ∈ T then (1 : ℝ) else 0) = 1 := fun T hT => if_pos ((mem_filter.mp hT).2 hcp)
    rw [if_pos hcp, sum_congr rfl hh,
      sum_const, nsmul_eq_mul, card_triples hp h2]
    ring
  · rw [triples_eq_image hp h2, sum_image (insert_pair_inj p Q)]
    simp [hcp,hc]

private lemma sum_filter_card_triples {α : Type*} (hp : p ⊆ Q) (h2 : p.card = 2)
    (A : Finset α) (f : α → ℕ) (hf : ∀ i ∈ A, f i ∈ Q) :
    (∑ T ∈ Q.powersetCard 3 with p ⊆ T, ((A.filter fun i => f i ∈ T).card : ℝ)) =
      (A.card : ℝ) + ((Q.card : ℝ) - 3) * (A.filter fun i => f i ∈ p).card := by
  have h (T : Finset ℕ) : ((A.filter fun i => f i ∈ T).card : ℝ) =
      ∑ i ∈ A, if f i ∈ T then (1 : ℝ) else 0 := by
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  simp_rw [h]
  rw [sum_comm, sum_congr rfl (fun i hi => sum_color_triples hp h2 (hf i hi)),
    sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul, mul_one]

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
  [DecidableRel G.Adj] (L : V → Finset ℕ) (s : Finset V) (σ x : V → ℕ)

/-- The signed spare after fixing the exterior of a triple at the given state. -/
noncomputable def tripleSpare (D : Finset V) (T : Finset ℕ) : ℝ :=
  ∑ i ∈ D, ((((residual G L s σ i) ∩ T).card : ℝ) -
    (((s.filter (G.Adj i)).filter fun j => x j ∈ T).card : ℝ))

variable {G L s σ x} {a b : ℕ} {D : Finset V}

lemma sum_tripleSpare_site (hL : ∀ i, L i ⊆ Q) (hx : x ∈ pinned G L s σ)
    (hab : a ≠ b) (hD : Cube.Active G L s x a b D) {i : V} (hi : i ∈ D) :
    (∑ T ∈ Q.powersetCard 3 with ({a,b} : Finset ℕ) ⊆ T,
      ((((residual G L s σ i) ∩ T).card : ℝ) -
        (((s.filter (G.Adj i)).filter fun j => x j ∈ T).card : ℝ))) =
      spare G L s σ i + ((Q.card : ℝ) - 3) * (2 - liveDeg G D i) := by
  let p : Finset ℕ := {a,b}
  let A := residual G L s σ i
  have h2 : p.card = 2 := by simp [p,hab]
  have hA : A ⊆ Q := (sdiff_subset.trans (hL i))
  have hpA : p ⊆ A := by
    intro c hc
    have hcp : c = a ∨ c = b := by simpa [p] using hc
    obtain ⟨_,ha,hb⟩ := hD.2.2.1 i hi
    refine mem_sdiff.mpr ⟨hcp.elim (fun h => h.symm ▸ ha) (fun h => h.symm ▸ hb),?_⟩
    intro he
    obtain ⟨j,hj,rfl⟩ := mem_image.mp he
    obtain ⟨hij,hjs⟩ := mem_sdiff.mp hj
    rw [← (mem_filter.mp hx).2 j hjs] at hcp
    exact hjs (hD.1 (hD.2.2.2 i hi j ((G.mem_neighborFinset ..).mp hij) hcp))
  have hp : p ⊆ Q := hpA.trans hA
  have hf (T : Finset ℕ) : A.filter (fun c => c ∈ T) = A ∩ T := by ext; simp
  have hl := sum_filter_card_triples hp h2 A (fun c => c) (fun _ hc => hA hc)
  simp_rw [hf, inter_eq_right.mpr hpA, h2, Nat.cast_ofNat] at hl
  have hn := sum_filter_card_triples hp h2 (s.filter (G.Adj i)) x
    (fun j _ => hL j (((mem_Ω_iff ..).mp (mem_filter.mp hx).1).1 j))
  have hd : (s.filter (G.Adj i)).filter (fun j => x j ∈ p) = D.filter (G.Adj i) := by
    ext j
    simp only [mem_filter, p, mem_insert, mem_singleton]
    exact ⟨fun h => ⟨hD.2.2.2 i hi j h.1.2 h.2, h.1.2⟩,
      fun h => ⟨⟨hD.1 h.1,h.2⟩,(hD.2.2.1 j h.1).1⟩⟩
  rw [hd] at hn
  rw [sum_sub_distrib, hl, hn]
  unfold spare liveDeg
  dsimp [A]
  ring

omit [DecidableEq V] [Fintype V] in
private lemma tree_correction (hD : (G.induce (↑D : Set V)).IsTree) :
    ∑ i ∈ D, (2 - (liveDeg G D i : ℝ)) = 2 := by
  let H := G.induce (↑D : Set V)
  have hd (i : ↥D) : H.degree i = liveDeg G D i := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    refine card_bij (fun j _ => j.val) ?_ (fun _ _ _ _ h => Subtype.ext h) ?_
    · intro j hj
      exact mem_filter.mpr ⟨j.property,(H.mem_neighborFinset ..).mp hj⟩
    · intro j hj
      obtain ⟨hj,hij⟩ := mem_filter.mp hj
      exact ⟨⟨j,hj⟩,(H.mem_neighborFinset ..).mpr hij,rfl⟩
  have hs : ∑ i ∈ D, liveDeg G D i = 2 * H.edgeFinset.card := by
    rw [← H.sum_degrees_eq_twice_card_edges]
    simp_rw [hd]
    exact (sum_coe_sort D (liveDeg G D)).symm
  have hc : H.edgeFinset.card + 1 = D.card := by
    rw [show H.edgeFinset.card + 1 = Fintype.card ↥D from hD.card_edgeFinset,
      Fintype.card_coe]
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul, ← Nat.cast_sum, hs, ← hc]
  push_cast
  ring

/-- The total spare across triples depends on the marked tree only through
its original spare, even when some triple spares are negative. -/
theorem sum_tripleSpare (hL : ∀ i, L i ⊆ Q) (hx : x ∈ pinned G L s σ)
    (hab : a ≠ b) (hD : Cube.Active G L s x a b D) :
    (∑ T ∈ Q.powersetCard 3 with ({a,b} : Finset ℕ) ⊆ T,
      tripleSpare G L s σ x D T) =
      (∑ i ∈ D, spare G L s σ i) + 2 * ((Q.card : ℝ) - 3) := by
  unfold tripleSpare
  rw [sum_comm, sum_congr rfl (fun _ hi => sum_tripleSpare_site hL hx hab hD hi),
    sum_add_distrib, ← mul_sum, tree_correction hD.2.1, mul_comm]

/-- Any canonical cube, at any orientation and with any marked tree. -/
theorem sum_tripleSpare_cube (hL : ∀ i, L i ⊆ Q) (j : Cube.J G L s σ)
    (t : Cube.I G L s σ j → Bool) (D : Cube.I G L s σ j) :
    (∑ T ∈ Q.powersetCard 3 with ({j.val.2.1,j.val.2.2} : Finset ℕ) ⊆ T,
      tripleSpare G L s σ (Cube.orient t) D.val T) =
      (∑ i ∈ D.val, spare G L s σ i) + 2 * ((Q.card : ℝ) - 3) := by
  refine sum_tripleSpare hL (Cube.legal (Cube.spec j).1 t) (Cube.spec j).2.1 ?_
  rw [← Cube.mem_trees, Cube.stable t]
  exact D.property

end Endpoint.Pinning
