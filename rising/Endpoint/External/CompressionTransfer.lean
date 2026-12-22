import Endpoint.External.CompressionRelease
import Endpoint.External.CompressionRetain
import Endpoint.External.BlockResidual

/-! # `eq:retain` on the original colouring space

For a dense island `Y` of the original graph and a fixed exterior, the
completions of `Y` with prescribed users of the pair are the exact-support
families of the induced list problem (`Order.inside`, `Order.lists`), which is
`Release.Dense` with `d = q / 1000`. The release constant `releaseC` then gives
the retention inequality with the internal nondegrees of `Y`.
-/

open Finset ColoringFiveQuarters Endpoint.Release

namespace Endpoint.External.Compression

universe u

variable {W : Type u} [Fintype W] [DecidableEq W] {G : SimpleGraph W} [DecidableRel G.Adj]
  {q : ℕ}

/-- Completions of the island `Y` with users `A` of `a` and `B` of `b`, at the
exterior of `y`. -/
def completions (G : SimpleGraph W) [DecidableRel G.Adj] (L : W → Finset ℕ) (Y : Finset W)
    (a b : ℕ) (y : W → ℕ) (A B : Finset W) : Finset (W → ℕ) :=
  (Ω G L).filter fun x => (∀ v, v ∉ Y → x v = y v) ∧
    Y.filter (fun v => x v = a) = A ∧ Y.filter (fun v => x v = b) = B

/-- The internal nondegree of a site in the island `Y`. -/
def islandNondeg (G : SimpleGraph W) [DecidableRel G.Adj] (Y : Finset W) (v : W) : ℕ :=
  Y.card - 1 - (G.neighborFinset v ∩ Y).card

/-- The release factor `∏_{v ∈ S} K / (D_v + 1)` with nondegrees internal to `Y`. -/
noncomputable def islandFactor (G : SimpleGraph W) [DecidableRel G.Adj] (Y : Finset W)
    (K : ℝ) (S : Finset W) : ℝ :=
  ∏ v ∈ S, K / (islandNondeg G Y v + 1)

/-- A dense block with a proper exterior is a dense island of the release lemma. -/
theorem dense_of_block (hq : 1000 ≤ q) (hdeg : ∀ v, G.degree v + 2 ≤ q) {Y : Finset W}
    (hY : DenseBlock G q Y) (y : W → ℕ) :
    Dense (Order.inside G Y) (range q) (Order.lists G (unifList q) Y y) (q / 1000) := by
  obtain ⟨h1, h2, h3⟩ := dense_inside hY
  rw [Fintype.card_coe] at h1 h2
  have hc : Fintype.card (↑(↑Y : Set W)) = Y.card := by simp
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [card_range]; exact hq
  · rw [card_range]; exact Nat.mul_div_le q 1000
  · rw [card_range, hc]; omega
  · rw [card_range, hc]; omega
  · intro v
    have := h3 v
    rw [Fintype.card_coe] at this
    rw [hc]
    omega
  · exact lists_sub Y y
  · exact lists_card hdeg Y y

/-- The internal nondegree is the nondegree in the induced graph. -/
theorem nondeg_inside {Y : Finset W} (v : ↥Y) :
    nondeg (Order.inside G Y) v = islandNondeg G Y v := by
  unfold nondeg islandNondeg
  rw [nonneighbors_card, Order.degree_inside]
  simp

/-- Completions of a labelled support at the exterior of `y` are the pastes
of the exact-support completions of the induced list problem. -/
theorem completions_card (L : W → Finset ℕ) {Y : Finset W} {y : W → ℕ} (hy : y ∈ Ω G L)
    (a b : ℕ) {A B : Finset W} (hA : A ⊆ Y) (hB : B ⊆ Y) :
    (completions G L Y a b y A B).card =
      (exact (Order.inside G Y) (Order.lists G L Y y) a b
        (Y.attach.filter fun v => (v : W) ∈ A) (Y.attach.filter fun v => (v : W) ∈ B)).card := by
  have key : completions G L Y a b y A B =
      (exact (Order.inside G Y) (Order.lists G L Y y) a b
        (Y.attach.filter fun v => (v : W) ∈ A) (Y.attach.filter fun v => (v : W) ∈ B)).image
        (Order.paste Y y) := by
    ext x
    simp only [completions, exact, mem_filter, mem_image]
    constructor
    · rintro ⟨hx, hout, hxa, hxb⟩
      have hp : x ∈ Pinning.pinned G L Y y := mem_filter.mpr ⟨hx, hout⟩
      rw [Order.pinned_eq G L Y y hy, mem_image] at hp
      obtain ⟨z, hz, rfl⟩ := hp
      refine ⟨z, ⟨hz, ?_, ?_⟩, rfl⟩
      · ext i
        have hi : (i : W) ∈ Y := i.2
        have hpi : Order.paste Y y z (i : W) = z i := by
          unfold Order.paste; rw [dif_pos hi]; rfl
        rw [← hxa]
        simp only [users, mem_filter, mem_univ, true_and]
        rw [hpi]
        exact ⟨fun h => ⟨mem_attach _ _, hi, h⟩, fun h => h.2.2⟩
      · ext i
        have hi : (i : W) ∈ Y := i.2
        have hpi : Order.paste Y y z (i : W) = z i := by
          unfold Order.paste; rw [dif_pos hi]; rfl
        rw [← hxb]
        simp only [users, mem_filter, mem_univ, true_and]
        rw [hpi]
        exact ⟨fun h => ⟨mem_attach _ _, hi, h⟩, fun h => h.2.2⟩
    · rintro ⟨z, ⟨hz, hza, hzb⟩, rfl⟩
      have hp := Order.paste_mem G L Y y hy hz
      refine ⟨(mem_filter.mp hp).1, (mem_filter.mp hp).2, ?_, ?_⟩
      · ext w
        by_cases hw : w ∈ Y
        · have := Finset.ext_iff.mp hza ⟨w, hw⟩
          simp only [users, mem_filter, mem_univ, true_and] at this ⊢
          have hpw : Order.paste Y y z w = z ⟨w, hw⟩ := by
            unfold Order.paste; rw [dif_pos hw]
          constructor
          · rintro ⟨_, h⟩; exact (this.mp (hpw.symm.trans h)).2
          · intro h; exact ⟨hw, hpw.trans (this.mpr ⟨mem_attach _ _, h⟩)⟩
        · simp only [mem_filter, hw, false_and, false_iff]
          exact fun h => hw (hA h)
      · ext w
        by_cases hw : w ∈ Y
        · have := Finset.ext_iff.mp hzb ⟨w, hw⟩
          simp only [users, mem_filter, mem_univ, true_and] at this ⊢
          have hpw : Order.paste Y y z w = z ⟨w, hw⟩ := by
            unfold Order.paste; rw [dif_pos hw]
          constructor
          · rintro ⟨_, h⟩; exact (this.mp (hpw.symm.trans h)).2
          · intro h; exact ⟨hw, hpw.trans (this.mpr ⟨mem_attach _ _, h⟩)⟩
        · simp only [mem_filter, hw, false_and, false_iff]
          exact fun h => hw (hB h)
  rw [key, card_image_of_injective _ (Order.paste_injective Y y)]

private lemma islandFactor_nonneg' (Y : Finset W) {K : ℝ} (hK : 0 ≤ K) (S : Finset W) :
    0 ≤ islandFactor G Y K S :=
  prod_nonneg fun _ _ => div_nonneg hK (by positivity)

omit [Fintype W] in
private lemma attach_filter_map {Y S : Finset W} (hS : S ⊆ Y) :
    (Y.attach.filter fun v : ↥Y => (v : W) ∈ S).map (Function.Embedding.subtype _) = S := by
  ext w
  simp only [mem_map, mem_filter, mem_attach, true_and, Function.Embedding.coe_subtype]
  constructor
  · rintro ⟨v, hv, rfl⟩; exact hv
  · intro hw; exact ⟨⟨w, hS hw⟩, hw, rfl⟩

omit [Fintype W] in
private lemma card_attach_filter {Y S : Finset W} (hS : S ⊆ Y) :
    (Y.attach.filter fun v : ↥Y => (v : W) ∈ S).card = S.card := by
  rw [← card_map (Function.Embedding.subtype _), attach_filter_map hS]

omit [Fintype W] in
private lemma attach_filter_sdiff (Y S T : Finset W) :
    (Y.attach.filter fun v : ↥Y => (v : W) ∈ S) \ (Y.attach.filter fun v : ↥Y => (v : W) ∈ T) =
      Y.attach.filter fun v : ↥Y => (v : W) ∈ S \ T := by
  ext v
  simp only [mem_sdiff, mem_filter, mem_attach, true_and]

omit [Fintype W] in
private lemma attach_filter_mono (Y : Finset W) {S T : Finset W} (h : S ⊆ T) :
    (Y.attach.filter fun v : ↥Y => (v : W) ∈ S) ⊆ Y.attach.filter fun v : ↥Y => (v : W) ∈ T := by
  intro v hv
  rw [mem_filter] at hv ⊢
  exact ⟨hv.1, h hv.2⟩

private lemma releaseFactor_inside {Y S : Finset W} (hS : S ⊆ Y) (K : ℝ) :
    releaseFactor (Order.inside G Y) K (Y.attach.filter fun v : ↥Y => (v : W) ∈ S) =
      islandFactor G Y K S := by
  unfold releaseFactor islandFactor
  conv_rhs => rw [← attach_filter_map hS]
  rw [prod_map]
  refine prod_congr rfl fun v _ => ?_
  rw [nondeg_inside]
  rfl

/-- Equation `eq:retain` on a dense island of the original graph, for every
retained subsupport with at least `127` users. -/
theorem global_retain (hq : 1000 ≤ q) (hdeg : ∀ v, G.degree v + 2 ≤ q) {Y : Finset W}
    (hY : DenseBlock G q Y) {y : W → ℕ} (hy : y ∈ Ω G (unifList q)) {a b : ℕ} (hab : a ≠ b)
    {A B A' B' : Finset W} (hA : A' ⊆ A) (hB : B' ⊆ B) (h127 : 127 ≤ A'.card + B'.card) :
    ((completions G (unifList q) Y a b y A B).card : ℝ) ≤
      (completions G (unifList q) Y a b y A' B').card *
        islandFactor G Y releaseC.{u} (A \ A') * islandFactor G Y releaseC.{u} (B \ B') := by
  have hK : (0 : ℝ) ≤ releaseC.{u} := le_of_lt releaseC_pos
  by_cases hAB : A ⊆ Y ∧ B ⊆ Y
  · obtain ⟨hAY, hBY⟩ := hAB
    have hA'Y := hA.trans hAY
    have hB'Y := hB.trans hBY
    have hd := dense_of_block hq hdeg hY y
    have h1 := retain_subset hK (releaseC_spec _ hd hab) (releaseC_spec _ hd hab.symm)
      (attach_filter_mono Y hA) (attach_filter_mono Y hB)
      (by rw [card_attach_filter hA'Y, card_attach_filter hB'Y]; exact h127)
    rw [completions_card _ hy a b hAY hBY, completions_card _ hy a b hA'Y hB'Y]
    rw [attach_filter_sdiff, attach_filter_sdiff,
      releaseFactor_inside (sdiff_subset.trans hAY),
      releaseFactor_inside (sdiff_subset.trans hBY)] at h1
    exact h1
  · have he : completions G (unifList q) Y a b y A B = ∅ := by
      refine eq_empty_of_forall_notMem fun x hx => hAB ?_
      obtain ⟨_, _, hxa, hxb⟩ := mem_filter.mp hx
      exact ⟨hxa ▸ filter_subset _ _, hxb ▸ filter_subset _ _⟩
    rw [he, card_empty, Nat.cast_zero]
    exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (islandFactor_nonneg' Y hK _))
      (islandFactor_nonneg' Y hK _)

end Endpoint.External.Compression
