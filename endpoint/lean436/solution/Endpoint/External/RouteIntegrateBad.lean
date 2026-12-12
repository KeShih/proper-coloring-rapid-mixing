import Endpoint.External.RouteIntegrateBridge
import Endpoint.External.RouteExploreDefs
import Endpoint.External.JointSupportBad
import Endpoint.External.Block
import Endpoint.FineRoutePartition

/-! # The exceptional set of the route comparison (`bad`, `herror`)

The routes start only from good lifts. A lift `(h, X)` of a marked edge with pair
`(a, b)`, mark `j` and exceptional set `J_exc` (a *tag*, `tags`) is bad if `X`
violates `eq:good` for this tag, or some singleton has fewer than `2 a q` legal
colours. All bad colourings form one exceptional set `failSet`, charged once,
before any path congestion factor (`route.tex`: "the exceptional probability
enters before the path comparison").

* `good_or_fail`: a marked colouring of a tag is a good lift or lies in `failSet`
  (this is the hypothesis `hbad` of `ofRoutes` once `good e u` is the indicator
  of `Good` for the tag of `e`);
* `bad_mass`: `ν(failSet) ≤ |tags| (C₂ 2^{-L} + errBound) + Σ_{s ∈ S} ν(A_s < a_s q)`,
  by `tail_bridge` for each tag and the floors `a_s ≥ 2a`;
* `tags_card`: `|tags| ≤ q² n (n+1)^{k₀}`;
* `errBound_le`: the error of Section 9 in terms of the Dirichlet form, the floor
  failures and the block comparison `eq:block` (`block_bound` on the fine route
  partition): only `eq:floors` and the regime `eq:regime` remain to make it small.
-/

open Finset ColoringFiveQuarters Endpoint.External.Discovery Endpoint.External.JointSupport
  Endpoint.External.RouteExplore

noncomputable section

namespace Endpoint.External.RouteIntegrate

universe u

variable {W : Type u} [Fintype W] [LinearOrder W] {G : SimpleGraph W} [DecidableRel G.Adj]
  {q : ℕ} (Γ : Geom G q)

/-- A tag: the ordered pair, the mark and the exceptional set. -/
abbrev Tag (W : Type u) := (ℕ × ℕ) × W × Finset W

/-- The possible tags: a pair of distinct colours of `[q]`, a mark, at most `k₀`
exceptional high singletons. -/
def tags (k0 : ℕ) : Finset (Tag W) :=
  ((range q ×ˢ range q).filter fun p => p.1 ≠ p.2) ×ˢ
    ((univ : Finset W) ×ˢ ((Γ.D.F.S \ Γ.D.F.low Γ.D.ζ).powerset.filter fun J => J.card ≤ k0))

/-- The exploration data of a tag. -/
def Geom.exT (t : Tag W) : Explorer G q := Γ.ex t.1.1 t.1.2 t.2.2

open scoped Classical in
/-- The bad colourings: a marked colouring of some tag violating `eq:good`, or a
singleton with fewer than `2 a q` legal colours. -/
def failSet (K : Constants) (L : ℕ) : Finset (W → ℕ) :=
  (Ω G (unifList q)).filter fun X =>
    (∃ t ∈ tags Γ K.k0, t.2.1 ∈ (Γ.exT t).core ∧ (Γ.exT t).IsUser X t.2.1 ∧
      (L < (Γ.exT t).Wc X t.2.1 ∨ K.C3 * L < (Γ.exT t).Ψ X t.2.1 ∨
        K.C4 * L < (Γ.exT t).leafSum X t.2.1 K.af)) ∨
    ∃ s ∈ Γ.D.F.S, ((avail G (unifList q) X s).card : ℝ) < 2 * (K.af * q)

open scoped Classical in
/-- The exceptional set on the state space. -/
def bad (K : Constants) (L : ℕ) : Finset ↥(Ω G (unifList q)) :=
  univ.filter fun x => x.val ∈ failSet Γ K L

private theorem card_small_subsets_le {α : Type*} [DecidableEq α] (A : Finset α) (k : ℕ) :
    (A.powerset.filter fun J => J.card ≤ k).card ≤ (A.card + 1) ^ k := by
  have h1 : (A.powerset.filter fun J => J.card ≤ k) ⊆
      (range (k + 1)).biUnion fun j => A.powersetCard j := by
    intro J hJ
    rw [mem_filter, mem_powerset] at hJ
    rw [mem_biUnion]
    exact ⟨J.card, mem_range.mpr (by omega), mem_powersetCard.mpr ⟨hJ.1, rfl⟩⟩
  calc _ ≤ ((range (k + 1)).biUnion fun j => A.powersetCard j).card := card_le_card h1
    _ ≤ ∑ j ∈ range (k + 1), (A.powersetCard j).card := card_biUnion_le
    _ = ∑ j ∈ range (k + 1), A.card.choose j := by simp [card_powersetCard]
    _ ≤ ∑ j ∈ range (k + 1), A.card ^ j * 1 ^ (k - j) * k.choose j := by
        refine sum_le_sum fun j hj => ?_
        have h2 := Nat.choose_le_pow A.card j
        have hc : 1 ≤ k.choose j := Nat.choose_pos (by have := mem_range.mp hj; omega)
        simp only [one_pow, mul_one]
        nlinarith
    _ = (A.card + 1) ^ k := (add_pow _ _ _).symm

theorem tags_card (k0 : ℕ) :
    ((tags Γ k0).card : ℝ) ≤ (q : ℝ) ^ 2 * Fintype.card W * ((Fintype.card W : ℝ) + 1) ^ k0 := by
  have hp : ((range q ×ˢ range q).filter fun p : ℕ × ℕ => p.1 ≠ p.2).card ≤ q ^ 2 := by
    refine (card_filter_le _ _).trans ?_
    rw [card_product, card_range, sq]
  have hJ : ((Γ.D.F.S \ Γ.D.F.low Γ.D.ζ).powerset.filter fun J => J.card ≤ k0).card ≤
      (Fintype.card W + 1) ^ k0 := by
    refine (card_small_subsets_le _ k0).trans (Nat.pow_le_pow_left ?_ _)
    have := card_le_univ (Γ.D.F.S \ Γ.D.F.low Γ.D.ζ)
    omega
  have h : (tags Γ k0).card ≤ q ^ 2 * Fintype.card W * (Fintype.card W + 1) ^ k0 := by
    unfold tags
    rw [card_product, card_product, card_univ, mul_assoc]
    exact Nat.mul_le_mul hp (Nat.mul_le_mul_left _ hJ)
  exact_mod_cast h

/-- A marked colouring of a tag is a good lift or bad. -/
theorem good_or_fail {K : Constants} {L : ℕ} {t : Tag W} (ht : t ∈ tags Γ K.k0)
    {X : W → ℕ} (hX : X ∈ Ω G (unifList q)) (hj : t.2.1 ∈ (Γ.exT t).core)
    (hm : (Γ.exT t).IsUser X t.2.1) :
    Good (Γ.exT t) K t.2.1 L X ∨ X ∈ failSet Γ K L := by
  by_cases hX' : X ∈ failSet Γ K L
  · exact Or.inr hX'
  · left
    have h1 : ¬ (L < (Γ.exT t).Wc X t.2.1 ∨ K.C3 * L < (Γ.exT t).Ψ X t.2.1 ∨
        K.C4 * L < (Γ.exT t).leafSum X t.2.1 K.af) := fun h =>
      hX' (mem_filter.mpr ⟨hX, Or.inl ⟨t, ht, hj, hm, h⟩⟩)
    have h2 : ∀ s ∈ Γ.D.F.S,
        ¬ ((avail G (unifList q) X s).card : ℝ) < 2 * (K.af * q) := fun s hs h =>
      hX' (mem_filter.mpr ⟨hX, Or.inr ⟨s, hs, h⟩⟩)
    simp only [not_or, not_lt] at h1
    exact ⟨hX, hm, h1.1, h1.2.1, h1.2.2, fun s hs => le_of_not_gt (h2 s hs)⟩

private theorem sum_union_le_rib {α : Type*} [DecidableEq α] (A B : Finset α) (g : α → ℝ)
    (hg : ∀ x, 0 ≤ g x) : ∑ x ∈ A ∪ B, g x ≤ ∑ x ∈ A, g x + ∑ x ∈ B, g x := by
  rw [← sum_union_inter]
  exact le_add_of_nonneg_right (sum_nonneg fun x _ => hg x)

private theorem sum_biUnion_le_rib {ι α : Type*} [DecidableEq α] (s : Finset ι)
    (t : ι → Finset α) (g : α → ℝ) (hg : ∀ x, 0 ≤ g x) :
    ∑ x ∈ s.biUnion t, g x ≤ ∑ i ∈ s, ∑ x ∈ t i, g x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [biUnion_insert, sum_insert hi]
    exact (sum_union_le_rib _ _ g hg).trans (add_le_add le_rfl ih)

private theorem errBound_nonneg (f : (W → ℕ) → ℝ) : 0 ≤ errBound Γ.D f := by
  have hnu := nu_nonneg (G := G) (q := q) f
  have h1 : 0 ≤ sweepErr Γ.D f := by
    unfold sweepErr failMass
    exact sum_nonneg fun s _ => add_nonneg (by positivity) (sum_nonneg fun x _ => hnu x)
  have h2 : 0 ≤ lowFail Γ.D f := by
    unfold lowFail
    exact sum_nonneg fun s _ => sum_nonneg fun x _ => hnu x
  unfold errBound
  positivity

/-- The `ν`-mass of the exceptional set. -/
theorem bad_mass {f : (W → ℕ) → ℝ} (hS : Scale Γ.D) (hf : finNormSq (Ω G (unifList q)) f = 1)
    {K : Constants} (hK : ∀ t ∈ tags Γ K.k0, Choice (Γ.exT t) K) (hKD : Γ.Matches K)
    (h2a : 2 * K.af ≤ Γ.D.aMin) (L : ℕ) :
    ∑ x ∈ bad Γ K L, (1 / ((Ω G (unifList q)).card : ℝ)) * f x ^ 2 ≤
      (tags Γ K.k0).card * (K.C2 Γ.D.F.η / 2 ^ L + errBound Γ.D f) +
        ∑ s ∈ Γ.D.F.S, failMass G q f (roundFloor Γ.D) s := by
  set N : ℝ := ((Ω G (unifList q)).card : ℝ) with hN
  set B : ℝ := K.C2 Γ.D.F.η / 2 ^ L + errBound Γ.D f with hB
  have hN0 : 0 ≤ 1 / N := by positivity
  set g : (W → ℕ) → ℝ := fun X => 1 / N * f X ^ 2 with hg
  have hg0 : ∀ X, 0 ≤ g X := fun X => mul_nonneg hN0 (sq_nonneg _)
  set Tl : Tag W → Finset (W → ℕ) := fun t =>
    if t.2.1 ∈ (Γ.exT t).core then
      ((Γ.exT t).marked t.2.1).filter (fun x => L < (Γ.exT t).Wc x t.2.1 ∨
        K.C3 * L < (Γ.exT t).Ψ x t.2.1 ∨ K.C4 * L < (Γ.exT t).leafSum x t.2.1 K.af)
    else ∅ with hTl
  set Fl : W → Finset (W → ℕ) := fun s =>
    (Ω G (unifList q)).filter fun X => (palette G q X s : ℝ) < roundFloor Γ.D s with hFl
  have hsub : failSet Γ K L ⊆ (tags Γ K.k0).biUnion Tl ∪ Γ.D.F.S.biUnion Fl := by
    intro X hX
    obtain ⟨hXΩ, hX'⟩ := mem_filter.mp hX
    rcases hX' with ⟨t, ht, hj, hm, hbad⟩ | ⟨s, hs, hlt⟩
    · refine mem_union_left _ (mem_biUnion.mpr ⟨t, ht, ?_⟩)
      simp only [hTl, if_pos hj]
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨hXΩ, hm⟩, hbad⟩
    · refine mem_union_right _ (mem_biUnion.mpr ⟨s, hs, mem_filter.mpr ⟨hXΩ, ?_⟩⟩)
      refine lt_of_lt_of_le hlt ?_
      unfold roundFloor
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (h2a.trans (Γ.D.aMin_le_floor s)) (Nat.cast_nonneg _)
  have hLHS : ∑ x ∈ bad Γ K L, 1 / N * f x ^ 2 = ∑ X ∈ failSet Γ K L, g X := by
    have hmap : (bad Γ K L).map (Function.Embedding.subtype _) = failSet Γ K L := by
      ext X
      simp only [bad, mem_map, mem_filter, mem_univ, true_and, Function.Embedding.coe_subtype]
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact hx
      · intro hX
        exact ⟨⟨X, (mem_filter.mp hX).1⟩, hX, rfl⟩
    rw [← hmap, sum_map]
    rfl
  have hBt : ∀ t ∈ tags Γ K.k0, 0 ≤ B := by
    intro t ht
    have hδ := (hK t ht).δ_spec
    have hR : 1 ≤ K.R Γ.D.F.η := by
      unfold Constants.R
      exact le_max_of_le_right (le_max_right _ _)
    have hRoot : 0 ≤ K.Root Γ.D.F.η := by
      unfold Constants.Root
      exact le_max_of_le_right (by linarith)
    have hC2 : 0 ≤ K.C2 Γ.D.F.η := by
      unfold Constants.C2
      have : 0 < K.δ Γ.D.F.η := hδ.1
      positivity
    have := errBound_nonneg Γ f
    positivity
  have hT : ∀ t ∈ tags Γ K.k0, ∑ X ∈ Tl t, g X ≤ B := by
    intro t ht
    by_cases hj : t.2.1 ∈ (Γ.exT t).core
    · simp only [hTl, if_pos hj]
      have hmem := mem_product.mp ht
      have h1 := mem_filter.mp hmem.1
      have h2 := mem_product.mp h1.1
      have := tail_bridge Γ hS h1.2 (mem_range.mp h2.1) (mem_range.mp h2.2) hf t.2.2
        (hK t ht) hKD hj L
      refine le_of_eq_of_le ?_ this
      refine sum_congr rfl fun X _ => ?_
      simp only [hg]
      ring
    · simp only [hTl, if_neg hj, sum_empty]
      exact hBt t ht
  have hF : ∀ s, ∑ X ∈ Fl s, g X = failMass G q f (roundFloor Γ.D) s := by
    intro s
    unfold failMass
    have hmap : (univ.filter fun x : ↥(Ω G (unifList q)) => (palette G q x.1 s : ℝ) < roundFloor Γ.D s).map
        (Function.Embedding.subtype _) = Fl s := by
      ext X
      simp only [hFl, mem_map, mem_filter, mem_univ, true_and, Function.Embedding.coe_subtype]
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact ⟨x.2, hx⟩
      · rintro ⟨hX, h⟩
        exact ⟨⟨X, hX⟩, h, rfl⟩
    rw [← hmap, sum_map]
    refine sum_congr rfl fun x _ => ?_
    simp only [hg, nu, Function.Embedding.coe_subtype]
    ring
  calc ∑ x ∈ bad Γ K L, 1 / N * f x ^ 2 = ∑ X ∈ failSet Γ K L, g X := hLHS
    _ ≤ ∑ X ∈ (tags Γ K.k0).biUnion Tl ∪ Γ.D.F.S.biUnion Fl, g X :=
        sum_le_sum_of_subset_of_nonneg hsub fun X _ _ => hg0 X
    _ ≤ ∑ X ∈ (tags Γ K.k0).biUnion Tl, g X + ∑ X ∈ Γ.D.F.S.biUnion Fl, g X :=
        sum_union_le_rib _ _ _ hg0
    _ ≤ ∑ t ∈ tags Γ K.k0, ∑ X ∈ Tl t, g X + ∑ s ∈ Γ.D.F.S, ∑ X ∈ Fl s, g X :=
        add_le_add (sum_biUnion_le_rib _ _ _ hg0) (sum_biUnion_le_rib _ _ _ hg0)
    _ ≤ (tags Γ K.k0).card * B + ∑ s ∈ Γ.D.F.S, failMass G q f (roundFloor Γ.D) s := by
        refine add_le_add ?_ (le_of_eq (sum_congr rfl fun s _ => hF s))
        have := sum_le_card_nsmul _ _ _ hT
        rwa [nsmul_eq_mul] at this

/-- The error of Section 9 through the Dirichlet form `D(f)`, the floor failures and
the block comparison `eq:block` on the fine route partition. -/
theorem errBound_le {f : (W → ℕ) → ℝ} (hdeg : ∀ v, G.degree v + 2 ≤ q)
    (hT : Endpoint.Pinning.TreeBound G (unifList q)) :
    errBound Γ.D f ≤
      ((rounds Γ.D : ℝ) + 1) * (Γ.D.F.S.card * (2 * Real.sqrt (2 *
          finInner (Ω G (unifList q)) f (Lop G (unifList q) f))) +
        ∑ s ∈ Γ.D.F.S, failMass G q f (roundFloor Γ.D) s) +
      rounds Γ.D * (4 * Real.sqrt (Endpoint.External.blockC.{u} * (q : ℝ) ^ 80 *
        finInner (Ω G (unifList q)) f (Lop G (unifList q) f))) +
      lowFail Γ.D f := by
  set D := finInner (Ω G (unifList q)) f (Lop G (unifList q) f) with hD
  set N : ℝ := ((Ω G (unifList q)).card : ℝ) with hN
  have hsite : ∀ s, siteEnergy G q f s ≤ D := by
    intro s
    rw [hD, finInner_Lop_eq_sum_normSq]
    exact single_le_sum (f := fun v => finNormSq (Ω G (unifList q)) (Qv G (unifList q) v f))
      (fun v _ => finNormSq_nonneg _ _) (mem_univ s)
  have hsweep : sweepErr Γ.D f ≤ Γ.D.F.S.card * (2 * Real.sqrt (2 * D)) +
      ∑ s ∈ Γ.D.F.S, failMass G q f (roundFloor Γ.D) s := by
    unfold sweepErr
    rw [sum_add_distrib]
    refine add_le_add ?_ le_rfl
    have := sum_le_card_nsmul Γ.D.F.S (fun s => 2 * Real.sqrt (2 * siteEnergy G q f s))
      (2 * Real.sqrt (2 * D)) (fun s _ => by
        have := hsite s
        gcongr)
    rwa [nsmul_eq_mul] at this
  have hisl : islandEnergy Γ.D f ≤ Endpoint.External.blockC.{u} * (q : ℝ) ^ 80 * D := by
    refine le_trans ?_ (Endpoint.External.block_bound Γ.D.F.routePartition hdeg hT f)
    have hpt : ∀ x : ↥(Ω G (unifList q)),
        ∑ i, (f x - Endpoint.Order.project G (unifList q) (Γ.D.F.Y i) f x) ^ 2 ≤
          Endpoint.Routing.departure (fun y : ↥(Ω G (unifList q)) => f y)
            (Endpoint.External.blockMean Γ.D.F.routePartition f) x := by
      intro x
      unfold Endpoint.Routing.departure
      have : ∑ i, (f x - Endpoint.Order.project G (unifList q) (Γ.D.F.Y i) f x) ^ 2 =
          ∑ b ∈ univ.map Γ.D.F.islandIndex, (f x - Endpoint.External.blockMean Γ.D.F.routePartition f b x) ^ 2 := by
        rw [sum_map]
        refine sum_congr rfl fun i _ => ?_
        simp only [Endpoint.External.blockMean, Fine.Setting.part_islandIndex]
      rw [this]
      exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun b _ _ => sq_nonneg _
    unfold islandEnergy finE
    calc ∑ i, (∑ y ∈ Ω G (unifList q),
          (f y - Endpoint.Order.project G (unifList q) (Γ.D.F.Y i) f y) ^ 2) / N
        = ∑ x : ↥(Ω G (unifList q)), 1 / N *
            ∑ i, (f x - Endpoint.Order.project G (unifList q) (Γ.D.F.Y i) f x) ^ 2 := by
          simp_rw [mul_sum]
          rw [sum_comm]
          refine sum_congr rfl fun i _ => ?_
          rw [← sum_coe_sort (Ω G (unifList q)), sum_div]
          refine sum_congr rfl fun x _ => ?_
          ring
      _ ≤ _ := sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hpt x) (by positivity)
  have hr : (0 : ℝ) ≤ rounds Γ.D := Nat.cast_nonneg _
  unfold errBound
  gcongr

end Endpoint.External.RouteIntegrate
