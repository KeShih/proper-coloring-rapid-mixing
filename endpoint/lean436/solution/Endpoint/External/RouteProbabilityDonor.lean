import Endpoint.External.RouteProbabilitySetup
import Endpoint.External.DonorJoint
import Endpoint.External.AvoidanceVector

/-! # The donor stage: existence and the vector bound

At a colouring `z` after compression, the donor pairs passing the four tests
form at least an eighth of all ordered pairs on every donor island
(`joint_eighth`). Under the product of the uniform laws on these sets, the
two kinds of forbidden events have probabilities at most `16/q` and
`1024/q²` and each island meets few of them, so the local dependency
condition holds (`donor_local`). The avoidance probability is then at least
`exp(-m'/4)`, which gives
`|goodVectors z| ≥ (M₀/8)^{m'} exp(-m'/4)` (`goodVectors_card`), i.e. the
probability of a prescribed vector is at most `e^{m'/4} (8/M₀)^{m'}`
(`route:vector`), and in particular the donor stage is never empty.
-/

open Finset ColoringFiveQuarters Endpoint.External.Donor Endpoint.External.Route
  Endpoint.External.Avoidance

namespace Endpoint.External.RouteModel

universe u

variable {W : Type u} [Fintype W] [LinearOrder W] {G : SimpleGraph W} [DecidableRel G.Adj]
  {q : ℕ} {P : BlockPartition G q}

namespace Setup

variable (S : Setup P)

/-- Each donor island has at least `M₀/8` good pairs. -/
theorem good_eighth (hS : S.Valid) {z : W → ℕ} (hz : S.DonorInputs z) (i : Fin S.m') :
    (donorPairs q S.a S.b).card ≤
      8 * (goodPairs G q S.a S.b (S.DY i) z (S.guarded z i) (S.hUsers z) (S.tcap i)).card := by
  obtain ⟨e, he', he⟩ := hz.ext
  exact joint_eighth hS.ne hS.aq hS.bq hz.q10 (hz.size i) (hz.users i) (he i) he' le_rfl
    (hz.guard i) (hz.cap i)

/-! ### The forbidden events -/

/-- The good pairs of donor island `i`. -/
private def gp (z : W → ℕ) (i : Fin S.m') : Finset (ℕ × ℕ) :=
  goodPairs G q S.a S.b (S.DY i) z (S.guarded z i) (S.hUsers z) (S.tcap i)

/-- An edge `u w` between two distinct donor islands, with a kind bit; the
events of the first kind (`true`) also require both ends to use the pair. -/
private def EvOk (z : W → ℕ) (k : W × W × Bool) : Prop :=
  ∃ i j : Fin S.m', i ≠ j ∧ k.1 ∈ S.DY i ∧ k.2.1 ∈ S.DY j ∧ G.Adj k.1 k.2.1 ∧
    (k.2.2 = true → (z k.1 = S.a ∨ z k.1 = S.b) ∧ (z k.2.1 = S.a ∨ z k.2.1 = S.b))

private instance (z : W → ℕ) : DecidablePred (S.EvOk z) := fun k => by
  unfold EvOk; infer_instance

/-- The index type of the forbidden events. -/
private abbrev Ev (z : W → ℕ) : Type u := {k : W × W × Bool // S.EvOk z k}

/-- The islands an event depends on. -/
private def evScope (z : W → ℕ) (k : S.Ev z) : Finset (Fin S.m') :=
  univ.filter fun i => k.1.1 ∈ S.DY i ∨ k.1.2.1 ∈ S.DY i

/-- The forbidden events. -/
private def evE (z : W → ℕ) (k : S.Ev z) (ω : Fin S.m' → ℕ × ℕ) : Prop :=
  (k.1.2.2 = true ∧ ∃ i j : Fin S.m', i ≠ j ∧ k.1.1 ∈ S.DY i ∧ k.1.2.1 ∈ S.DY j ∧
      designated S.a (ω i) (z k.1.1) = designated S.a (ω j) (z k.1.2.1)) ∨
  (k.1.2.2 = false ∧ ∃ i j : Fin S.m', i ≠ j ∧ k.1.1 ∈ S.DY i ∧ k.1.2.1 ∈ S.DY j ∧
      ((ω i).1 = z k.1.1 ∨ (ω i).2 = z k.1.1) ∧ ((ω j).1 = z k.1.2.1 ∨ (ω j).2 = z k.1.2.1))

private instance (z : W → ℕ) (k : S.Ev z) : DecidablePred (S.evE z k) := fun ω => by
  unfold evE; infer_instance

private lemma DY_disj (hS : S.Valid) {i j : Fin S.m'} (h : i ≠ j) :
    Disjoint (S.DY i) (S.DY j) := by
  apply P.disjoint
  intro h'
  exact h (hS.don_inj (hS.isl_inj h'))

private lemma DY_eq (hS : S.Valid) {i j : Fin S.m'} {u : W} (hi : u ∈ S.DY i)
    (hj : u ∈ S.DY j) : i = j := by
  by_contra h
  exact Finset.disjoint_left.mp (S.DY_disj hS h) hi hj

private lemma prob_congr' {ι α : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq α]
    (S' : ι → Finset α) {A B : (ι → α) → Prop} [DecidablePred A] [DecidablePred B]
    (h : ∀ ω, A ω ↔ B ω) : prob S' A = prob S' B := by
  unfold prob
  rw [filter_congr (fun ω _ => h ω)]

private lemma gp_nonempty (hS : S.Valid) {z : W → ℕ} (hz : S.DonorInputs z) (i : Fin S.m') :
    (S.gp z i).Nonempty := by
  rw [← Finset.card_pos]
  have h1 := S.good_eighth hS hz i
  have h2 := donorPairs_card hS.ne hS.aq hS.bq
  have hq := hz.q10
  have h3 : 0 < (donorPairs q S.a S.b).card := by
    rw [h2]; exact Nat.mul_pos (by omega) (by omega)
  exact Nat.pos_of_ne_zero (fun h0 => by unfold gp at h0; rw [h0] at h1; omega)

private lemma prob_first (hS : S.Valid) {z : W → ℕ} (hz : S.DonorInputs z) (k : S.Ev z)
    (hk : k.1.2.2 = true) : prob (S.gp z) (S.evE z k) ≤ 16 / q := by
  obtain ⟨i, j, hij, hu, hw, -, -⟩ := k.2
  have hq := hz.q10
  rw [prob_congr' (S.gp z)
    (B := fun ω => designated S.a (ω i) (z k.1.1) = designated S.a (ω j) (z k.1.2.1))
    (fun ω => ?_)]
  · exact first_kind_le (S.gp z) (S.gp_nonempty hS hz) hij (by omega) S.a _ _
      (fun c => marginal_designated hS.ne hS.aq hS.bq (by omega) (filter_subset _ _)
        (S.good_eighth hS hz j) _ c)
  · simp only [evE, hk, true_and, Bool.true_eq_false, false_and, or_false]
    constructor
    · rintro ⟨i', j', -, hu', hw', h⟩
      rw [S.DY_eq hS hu hu', S.DY_eq hS hw hw']
      exact h
    · intro h
      exact ⟨i, j, hij, hu, hw, h⟩

private lemma prob_second (hS : S.Valid) {z : W → ℕ} (hz : S.DonorInputs z) (k : S.Ev z)
    (hk : k.1.2.2 = false) : prob (S.gp z) (S.evE z k) ≤ 1024 / (q : ℝ) ^ 2 := by
  obtain ⟨i, j, hij, hu, hw, -, -⟩ := k.2
  have hq := hz.q10
  rw [prob_congr' (S.gp z)
    (B := fun ω => ((ω i).1 = z k.1.1 ∨ (ω i).2 = z k.1.1) ∧
      ((ω j).1 = z k.1.2.1 ∨ (ω j).2 = z k.1.2.1))
    (fun ω => ?_)]
  · exact second_kind_le (S.gp z) (S.gp_nonempty hS hz) hij (by omega) _ _
      (marginal_either hS.ne hS.aq hS.bq (by omega) (filter_subset _ _)
        (S.good_eighth hS hz i) _)
      (marginal_either hS.ne hS.aq hS.bq (by omega) (filter_subset _ _)
        (S.good_eighth hS hz j) _)
  · simp only [evE, hk, Bool.false_eq_true, false_and, true_and, false_or]
    constructor
    · rintro ⟨i', j', -, hu', hw', h⟩
      rw [S.DY_eq hS hu hu', S.DY_eq hS hw hw']
      exact h
    · intro h
      exact ⟨i, j, hij, hu, hw, h⟩

private lemma scope_nonempty (z : W → ℕ) (k : S.Ev z) : (S.evScope z k).Nonempty := by
  obtain ⟨i, j, -, hu, -, -, -⟩ := k.2
  exact ⟨i, mem_filter.mpr ⟨mem_univ _, Or.inl hu⟩⟩

private lemma scope_card (hS : S.Valid) (z : W → ℕ) (k : S.Ev z) :
    (S.evScope z k).card ≤ 2 := by
  unfold evScope
  rw [filter_or]
  refine (card_union_le _ _).trans ?_
  have h1 : ∀ x : W, (univ.filter fun i : Fin S.m' => x ∈ S.DY i).card ≤ 1 := by
    intro x
    rw [card_le_one]
    intro i hi j hj
    exact S.DY_eq hS (mem_filter.mp hi).2 (mem_filter.mp hj).2
  have := h1 k.1.1
  have := h1 k.1.2.1
  omega

private lemma evE_depends (z : W → ℕ) (k : S.Ev z) :
    Avoidance.DependsOn (S.evE z k) (S.evScope z k) := by
  intro ω ω' h
  have hu : ∀ i, k.1.1 ∈ S.DY i → ω i = ω' i := fun i hi =>
    h i (mem_filter.mpr ⟨mem_univ _, Or.inl hi⟩)
  have hw : ∀ i, k.1.2.1 ∈ S.DY i → ω i = ω' i := fun i hi =>
    h i (mem_filter.mpr ⟨mem_univ _, Or.inr hi⟩)
  unfold evE
  constructor
  · rintro (⟨hb, i, j, hij, hi, hj, he⟩ | ⟨hb, i, j, hij, hi, hj, he⟩)
    · exact Or.inl ⟨hb, i, j, hij, hi, hj, by rw [← hu i hi, ← hw j hj]; exact he⟩
    · exact Or.inr ⟨hb, i, j, hij, hi, hj, by rw [← hu i hi, ← hw j hj]; exact he⟩
  · rintro (⟨hb, i, j, hij, hi, hj, he⟩ | ⟨hb, i, j, hij, hi, hj, he⟩)
    · exact Or.inl ⟨hb, i, j, hij, hi, hj, by rw [hu i hi, hw j hj]; exact he⟩
    · exact Or.inr ⟨hb, i, j, hij, hi, hj, by rw [hu i hi, hw j hj]; exact he⟩

private lemma card_pairs_le (U : Finset W) (N : W → Finset W) {e : ℕ}
    (h : ∀ u ∈ U, (N u).card ≤ e) :
    ((U ×ˢ (univ : Finset W)).filter fun p => p.2 ∈ N p.1).card ≤ U.card * e := by
  calc _ ≤ (U.biUnion fun u => (N u).image fun w => (u, w)).card := by
        apply card_le_card
        intro p hp
        rw [mem_filter, mem_product] at hp
        rw [mem_biUnion]
        exact ⟨p.1, hp.1.1, mem_image.mpr ⟨p.2, hp.2, rfl⟩⟩
    _ ≤ ∑ u ∈ U, ((N u).image fun w => (u, w)).card := card_biUnion_le
    _ ≤ ∑ _u ∈ U, e := sum_le_sum fun u hu => card_image_le.trans (h u hu)
    _ = U.card * e := by rw [sum_const, smul_eq_mul]

private lemma count_side (hS : S.Valid) (z : W → ℕ) (i : Fin S.m') {e : ℕ}
    (hext : ∀ u ∈ S.DY i, ((G.neighborFinset u).filter fun w => w ∉ S.DY i).card ≤ e)
    (b : Bool) (U : Finset W) (hUY : U ⊆ S.DY i)
    (hU1 : ∀ k : S.Ev z, k.1.2.2 = b → k.1.1 ∈ S.DY i → k.1.1 ∈ U)
    (hU2 : ∀ k : S.Ev z, k.1.2.2 = b → k.1.2.1 ∈ S.DY i → k.1.2.1 ∈ U) :
    (univ.filter fun k : S.Ev z => i ∈ S.evScope z k ∧ k.1.2.2 = b).card ≤
      U.card * e + U.card * e := by
  set N : W → Finset W := fun u => (G.neighborFinset u).filter fun w => w ∉ S.DY i with hN
  have hP := card_pairs_le U N (fun u hu => hext u (hUY hu))
  have hsub : (univ.filter fun k : S.Ev z => i ∈ S.evScope z k ∧ k.1.2.2 = b) ⊆
      (univ.filter fun k : S.Ev z => k.1.1 ∈ S.DY i ∧ k.1.2.2 = b) ∪
        (univ.filter fun k : S.Ev z => k.1.2.1 ∈ S.DY i ∧ k.1.2.2 = b) := by
    intro k hk
    simp only [mem_filter, mem_univ, true_and, evScope, mem_union] at hk ⊢
    rcases hk with ⟨hu | hw, hb⟩
    · exact Or.inl ⟨hu, hb⟩
    · exact Or.inr ⟨hw, hb⟩
  have h1 : (univ.filter fun k : S.Ev z => k.1.1 ∈ S.DY i ∧ k.1.2.2 = b).card ≤
      U.card * e := by
    refine le_trans (card_le_card_of_injOn (fun k => (k.1.1, k.1.2.1)) ?_ ?_) hP
    · intro k hk
      rw [mem_coe, mem_filter] at hk
      obtain ⟨-, hu, hb⟩ := hk
      obtain ⟨i0, j0, hij, hu0, hw0, hadj, -⟩ := k.2
      have hi0 : i = i0 := S.DY_eq hS hu hu0
      rw [mem_coe, mem_filter, mem_product, hN, mem_filter, SimpleGraph.mem_neighborFinset]
      exact ⟨⟨hU1 k hb hu, mem_univ _⟩, hadj,
        fun hw => hij (hi0.symm.trans (S.DY_eq hS hw hw0))⟩
    · intro k hk k' hk' heq
      rw [mem_coe, mem_filter] at hk hk'
      simp only [Prod.mk.injEq] at heq
      exact Subtype.ext (Prod.ext heq.1 (Prod.ext heq.2 (hk.2.2.trans hk'.2.2.symm)))
  have h2 : (univ.filter fun k : S.Ev z => k.1.2.1 ∈ S.DY i ∧ k.1.2.2 = b).card ≤
      U.card * e := by
    refine le_trans (card_le_card_of_injOn (fun k => (k.1.2.1, k.1.1)) ?_ ?_) hP
    · intro k hk
      rw [mem_coe, mem_filter] at hk
      obtain ⟨-, hw, hb⟩ := hk
      obtain ⟨i0, j0, hij, hu0, hw0, hadj, -⟩ := k.2
      have hj0 : i = j0 := S.DY_eq hS hw hw0
      rw [mem_coe, mem_filter, mem_product, hN, mem_filter, SimpleGraph.mem_neighborFinset]
      exact ⟨⟨hU2 k hb hw, mem_univ _⟩, hadj.symm,
        fun hu => hij ((S.DY_eq hS hu hu0).symm.trans hj0)⟩
    · intro k hk k' hk' heq
      rw [mem_coe, mem_filter] at hk hk'
      simp only [Prod.mk.injEq] at heq
      exact Subtype.ext (Prod.ext heq.2 (Prod.ext heq.1 (hk.2.2.trans hk'.2.2.symm)))
  exact (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add h1 h2))

private lemma sparse_arith {q e D : ℕ} (hq : 0 < q) (hD : 1000 * D ≤ 1001 * q)
    (he : 100000 * e ≤ q) :
    ((127 * e + 127 * e : ℕ) : ℝ) * (16 / q) + ((D * e + D * e : ℕ) : ℝ) * (1024 / (q : ℝ) ^ 2)
      ≤ 1 / 16 := by
  have hq' : (0:ℝ) < q := by exact_mod_cast hq
  have hD' : (1000:ℝ) * D ≤ 1001 * q := by exact_mod_cast hD
  have he' : (100000:ℝ) * e ≤ q := by exact_mod_cast he
  have he0 : (0:ℝ) ≤ e := by positivity
  have key : ((127 * e + 127 * e : ℕ) : ℝ) * (16 / q) +
      ((D * e + D * e : ℕ) : ℝ) * (1024 / (q : ℝ) ^ 2) =
      (4064 * e * q + 2048 * D * e) / (q : ℝ) ^ 2 := by
    push_cast
    field_simp
    ring
  rw [key, div_le_iff₀ (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_right hD' he0, mul_le_mul_of_nonneg_right he' hq'.le]

/-- The forbidden events met at one island have total probability at most `1/16`. -/
private lemma island_sum (hS : S.Valid) {z : W → ℕ} (hz : S.DonorInputs z) (i : Fin S.m') :
    ∑ k ∈ univ.filter (fun k => i ∈ S.evScope z k), prob (S.gp z) (S.evE z k) ≤ 1 / 16 := by
  obtain ⟨e, he', he⟩ := hz.ext
  have hq : 0 < q := by have := hz.q10; omega
  set D := 1001 * q / 1000 with hD
  have hDle : 1000 * D ≤ 1001 * q := Nat.mul_div_le (1001 * q) 1000
  have hYD : ∀ j, (S.DY j).card ≤ D := fun j => by
    rw [hD, Nat.le_div_iff_mul_le (by norm_num)]
    have := hz.size j
    omega
  refine (island_sum_le (S := S.gp z) (E := S.evE z) (scope := S.evScope z)
    (kind := fun k => k.1.2.2) hq (n₁ := 127 * e + 127 * e) (n₂ := D * e + D * e)
    (fun k hk => S.prob_first hS hz k hk) (fun k hk => S.prob_second hS hz k hk) ?_ ?_ i).trans
    (sparse_arith hq hDle he')
  · intro j
    have hc := S.count_side hS z j (he j) true
      ((S.DY j).filter fun u => z u = S.a ∨ z u = S.b) (filter_subset _ _)
      (fun k hb hu => mem_filter.mpr ⟨hu, ((Subtype.prop k).choose_spec.choose_spec.2.2.2.2 hb).1⟩)
      (fun k hb hw => mem_filter.mpr ⟨hw, ((Subtype.prop k).choose_spec.choose_spec.2.2.2.2 hb).2⟩)
    have hU := hz.users j
    exact hc.trans (Nat.add_le_add (Nat.mul_le_mul_right e hU) (Nat.mul_le_mul_right e hU))
  · intro j
    have hc := S.count_side hS z j (he j) false (S.DY j) subset_rfl
      (fun _ _ hu => hu) (fun _ _ hw => hw)
    have hY := hYD j
    exact hc.trans (Nat.add_le_add (Nat.mul_le_mul_right e hY) (Nat.mul_le_mul_right e hY))

/-- `donor_local`: the local dependency condition of the donor events. -/
private lemma donor_local (hS : S.Valid) {z : W → ℕ} (hz : S.DonorInputs z) :
    Local (S.gp z) (S.evE z) (S.evScope z) :=
  local_of_sums (S.gp_nonempty hS hz) (S.scope_nonempty z) (S.evE_depends z) (S.scope_card hS z)
    (S.island_sum hS hz)

private lemma avoids_iff (z : W → ℕ) (v : Fin S.m' → ℕ × ℕ) :
    S.Avoids z v ↔ avoid (S.evE z) univ v := by
  constructor
  · rintro ⟨h1, h2⟩ ⟨⟨u, w, b⟩, i0, j0, hij0, hu0, hw0, hadj, husers⟩ - hk
    unfold evE at hk
    rcases hk with ⟨hb, i, j, hij, hu, hw, he⟩ | ⟨hb, i, j, hij, hu, hw, he1, he2⟩
    · obtain ⟨hzu, hzw⟩ := husers hb
      exact h1 i j hij u hu w hw hadj hzu hzw he
    · exact h2 i j hij u hu w hw hadj ⟨he1.imp Eq.symm Eq.symm, he2.imp Eq.symm Eq.symm⟩
  · intro h
    refine ⟨?_, ?_⟩
    · intro i j hij u hu w hw hadj hzu hzw heq
      exact h ⟨(u, w, true), i, j, hij, hu, hw, hadj, fun _ => ⟨hzu, hzw⟩⟩ (mem_univ _)
        (Or.inl ⟨rfl, i, j, hij, hu, hw, heq⟩)
    · rintro i j hij u hu w hw hadj ⟨h1, h2⟩
      exact h ⟨(u, w, false), i, j, hij, hu, hw, hadj, fun hb => absurd hb Bool.false_ne_true⟩
        (mem_univ _)
        (Or.inr ⟨rfl, i, j, hij, hu, hw, h1.imp Eq.symm Eq.symm, h2.imp Eq.symm Eq.symm⟩)

/-- The number of good donor vectors. -/
theorem goodVectors_card (hS : S.Valid) {z : W → ℕ} (hz : S.DonorInputs z) :
    (((q : ℝ) - 2) * ((q : ℝ) - 3) / 8) ^ S.m' * Real.exp (-(S.m' : ℝ) / 4) ≤
      ((S.goodVectors z).card : ℝ) := by
  have hq := hz.q10
  have hq' : (10000:ℝ) ≤ q := by exact_mod_cast hq
  have hL := S.donor_local hS hz
  have hexp := avoid_all_exp hL
  have htot := total_of_sums (S.scope_nonempty z) (S.island_sum hS hz)
  rw [Fintype.card_fin] at htot
  have hcard : S.goodVectors z = (space (S.gp z)).filter (avoid (S.evE z) univ) := by
    ext v
    unfold goodVectors space
    simp only [mem_filter]
    exact and_congr_right (fun _ => S.avoids_iff z v)
  have hpos : 0 < (space (S.gp z)).card := by
    rw [space_card]
    exact prod_pos (fun i _ => (S.gp_nonempty hS hz i).card_pos)
  have hpos' : ((space (S.gp z)).card : ℝ) ≠ 0 := by exact_mod_cast hpos.ne'
  have hprob : ((S.goodVectors z).card : ℝ) =
      (space (S.gp z)).card * prob (S.gp z) (avoid (S.evE z) univ) := by
    rw [hcard]
    unfold prob
    field_simp
  have hM0 : 0 ≤ ((q : ℝ) - 2) * ((q : ℝ) - 3) / 8 :=
    div_nonneg (mul_nonneg (by linarith) (by linarith)) (by norm_num)
  have hgp : ∀ i, ((q : ℝ) - 2) * ((q : ℝ) - 3) / 8 ≤ ((S.gp z i).card : ℝ) := by
    intro i
    have h1 : (donorPairs q S.a S.b).card ≤ 8 * (S.gp z i).card := S.good_eighth hS hz i
    rw [donorPairs_card hS.ne hS.aq hS.bq] at h1
    have h2 : (((q - 2) * (q - 3) : ℕ) : ℝ) ≤ ((8 * (S.gp z i).card : ℕ) : ℝ) := by
      exact_mod_cast h1
    rw [Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_mul] at h2
    push_cast at h2
    linarith
  have hsp : (((q : ℝ) - 2) * ((q : ℝ) - 3) / 8) ^ S.m' ≤ ((space (S.gp z)).card : ℝ) := by
    rw [space_card]
    push_cast
    calc _ = ∏ _i : Fin S.m', (((q : ℝ) - 2) * ((q : ℝ) - 3) / 8) := by
          rw [prod_const, card_univ, Fintype.card_fin]
      _ ≤ _ := prod_le_prod₀ (fun _ _ => hM0) (fun i _ => hgp i)
  have hex : Real.exp (-(S.m' : ℝ) / 4) ≤ prob (S.gp z) (avoid (S.evE z) univ) := by
    refine le_trans (Real.exp_le_exp.mpr ?_) hexp
    linarith
  rw [hprob]
  exact mul_le_mul hsp hex (Real.exp_pos _).le (Nat.cast_nonneg _)

theorem goodVectors_nonempty (hS : S.Valid) {z : W → ℕ} (hz : S.DonorInputs z) :
    (S.goodVectors z).Nonempty := by
  have h := S.goodVectors_card hS hz
  have hq : (10000:ℝ) ≤ q := by exact_mod_cast hz.q10
  have hpos : 0 < (((q : ℝ) - 2) * ((q : ℝ) - 3) / 8) ^ S.m' * Real.exp (-(S.m' : ℝ) / 4) :=
    mul_pos (pow_pos (div_pos (mul_pos (by linarith) (by linarith)) (by norm_num)) _)
      (Real.exp_pos _)
  rw [← Finset.card_pos]
  exact_mod_cast hpos.trans_le h

/-- `route:vector`: a prescribed donor vector has probability at most
`e^{m'/4} (8/M₀)^{m'}`. -/
theorem vector_prob (hS : S.Valid) {z : W → ℕ} (hz : S.DonorInputs z) :
    1 / ((S.goodVectors z).card : ℝ) ≤
      Real.exp ((S.m' : ℝ) / 4) * (8 / (((q : ℝ) - 2) * ((q : ℝ) - 3))) ^ S.m' := by
  have h := S.goodVectors_card hS hz
  have hq : (10000:ℝ) ≤ q := by exact_mod_cast hz.q10
  set M := ((q : ℝ) - 2) * ((q : ℝ) - 3) with hM
  have hMpos : 0 < M := mul_pos (by linarith) (by linarith)
  have hLpos : 0 < (M / 8) ^ S.m' * Real.exp (-(S.m' : ℝ) / 4) :=
    mul_pos (pow_pos (by positivity) _) (Real.exp_pos _)
  calc 1 / ((S.goodVectors z).card : ℝ)
      ≤ 1 / ((M / 8) ^ S.m' * Real.exp (-(S.m' : ℝ) / 4)) := one_div_le_one_div_of_le hLpos h
    _ = Real.exp ((S.m' : ℝ) / 4) * (8 / M) ^ S.m' := by
        rw [eq_comm, eq_div_iff hLpos.ne']
        have h8 : (8 / M) * (M / 8) = 1 := by field_simp
        have h0 : (S.m' : ℝ) / 4 + -(S.m' : ℝ) / 4 = 0 := by ring
        calc Real.exp ((S.m' : ℝ) / 4) * (8 / M) ^ S.m' *
              ((M / 8) ^ S.m' * Real.exp (-(S.m' : ℝ) / 4))
            = ((8 / M) ^ S.m' * (M / 8) ^ S.m') *
                (Real.exp ((S.m' : ℝ) / 4) * Real.exp (-(S.m' : ℝ) / 4)) := by ring
          _ = 1 := by rw [← mul_pow, h8, one_pow, ← Real.exp_add, h0, Real.exp_zero, one_mul]

end Setup

end Endpoint.External.RouteModel
