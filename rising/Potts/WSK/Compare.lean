import Potts.WSK.Kernel
import Potts.Forest.Energy

/-! # Mode-wise comparison of the forest generator with the WSK pair updates

Fix the hard instance `H = G` with lists `range q` and unit masses. For a pair
`a ≠ b` the active trees `Potts.trees G L x a b` are exactly the components of
the two-color subgraph that induce trees, so they form a subfamily of all
components `comps G x a b` (`trees_subset_comps`). Write `B` for the average
over the tree cube (`hat · ∅`) and `A = pairAvg` for the average over the full
component cube. Then:

* `A (B f) = A f` (`pairAvg_hat_empty`): the tree cube refines the component cube;
* `Σ_x f · F_{ab} f ≤ Σ_x f^2 - Σ_x (B f)^2`, since on every tree cube the
  pair operator has multiplier `1 / min_{D ∈ S} |D| ∈ (0, 1]` on the nonempty
  modes `S` and `0` on the constant mode (Parseval);
* `Σ_x (A f)^2 = Σ_x (A (B f))^2 ≤ Σ_x (B f)^2` (contraction).

Hence `⟨f, F_{ab} f⟩ ≤ ⟨f, (I - A_{ab}) f⟩` in counting measure
(`pair_energy_le`), and summing over pairs, `⟨f, F f⟩ ≤ Σ_{a<b<q} ⟨f, (I - A_{ab}) f⟩`
(`gen_energy_le`). No pointwise comparison of transition probabilities is used.
-/

open Finset ColoringFiveQuarters

set_option linter.unusedSectionVars false

namespace Potts.WSK

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {x : V → ℕ} {a b q : ℕ}

/-- Every active tree is a component of the two-color subgraph. -/
theorem trees_subset_comps (L : V → Finset ℕ) (x : V → ℕ) (a b : ℕ) :
    Potts.trees G L x a b ⊆ comps G x a b := by
  intro D hD
  have hact := CubeCalc.active_of_mem hD
  obtain ⟨v, hv⟩ := hact.ne
  have hvc := (hact.2.2.1 v hv).1
  rw [mem_comps]
  refine ⟨v, hvc, ?_⟩
  ext w
  rw [mem_comp]
  constructor
  · intro h
    obtain ⟨p⟩ := h
    have hwalk : ∀ {u w : V}, (kempeGraph G x a b).Walk u w → u ∈ D → w ∈ D := by
      intro u w p
      induction p with
      | nil => exact id
      | @cons u' u'' _ hxy _ ih => exact fun hu => ih (hact.2.2.2 u' hu u'' hxy.1 hxy.2.2)
    exact hwalk p hv
  · intro hw
    let DS := (↑D : Set V)
    have r : Relation.ReflTransGen (G.induce DS).Adj (⟨v, hv⟩ : DS) (⟨w, hw⟩ : DS) :=
      (SimpleGraph.reachable_iff_reflTransGen ..).mp (hact.2.1.connected.preconnected _ _)
    suffices H : ∀ u : DS, Relation.ReflTransGen (G.induce DS).Adj ⟨v, hv⟩ u →
        (kempeGraph G x a b).Reachable v u from H _ r
    intro u hu
    induction hu with
    | refl => exact SimpleGraph.Reachable.refl _
    | @tail c d _ hcd ih =>
      have hcd' : G.Adj (c : V) d := hcd
      exact ih.trans (SimpleGraph.Adj.reachable
        ⟨hcd', (hact.2.2.1 _ c.property).1, (hact.2.2.1 _ d.property).1⟩)

/-- Flipping any family keeps the active trees. -/
theorem trees_flip_any (L : V → Finset ℕ) (x : V → ℕ) (a b : ℕ) (T : Finset (Finset V)) :
    Potts.trees G L (Potts.flip x a b T) a b = Potts.trees G L x a b := by
  ext D
  simp only [Endpoint.Pinning.Cube.mem_trees, Endpoint.Pinning.Cube.Active,
    CubeCalc.flip_in_pair]

/-- The component cube average of the tree cube average is the component cube
average: `A (B f) = A f`. -/
theorem pairAvg_hat_empty (L : V → Finset ℕ) (f : (V → ℕ) → ℝ) (x : V → ℕ) :
    pairAvg G a b (fun y => Potts.hat G L f y a b ∅) x = pairAvg G a b f x := by
  have hsub := trees_subset_comps (G := G) L x a b
  unfold pairAvg
  have h1 : ∀ T ∈ (comps G x a b).powerset, Potts.hat G L f (Potts.flip x a b T) a b ∅ =
      (∑ T' ∈ (Potts.trees G L x a b).powerset, f (Potts.flip x a b (symmDiff T T'))) /
        2 ^ (Potts.trees G L x a b).card := by
    intro T hT
    unfold Potts.hat
    rw [trees_flip_any]
    congr 1
    refine sum_congr rfl fun T' hT' => ?_
    rw [CubeCalc.chi_empty_left, one_mul,
      flip_flip_comps (mem_powerset.mp hT) ((mem_powerset.mp hT').trans hsub)]
  rw [sum_congr rfl h1, ← sum_div, sum_comm]
  have h2 : ∀ T' ∈ (Potts.trees G L x a b).powerset,
      ∑ T ∈ (comps G x a b).powerset, f (Potts.flip x a b (symmDiff T T')) =
        ∑ T ∈ (comps G x a b).powerset, f (Potts.flip x a b T) := by
    intro T' hT'
    have hT'c := (mem_powerset.mp hT').trans hsub
    refine sum_nbij' (fun T => symmDiff T' T) (fun T => symmDiff T' T) ?_ ?_ ?_ ?_ ?_
    · intro T hT
      exact mem_powerset.mpr (CubeCalc.symmDiff_subset_of hT'c (mem_powerset.mp hT))
    · intro T hT
      exact mem_powerset.mpr (CubeCalc.symmDiff_subset_of hT'c (mem_powerset.mp hT))
    · intro T _
      exact symmDiff_symmDiff_cancel_left T' T
    · intro T _
      exact symmDiff_symmDiff_cancel_left T' T
    · intro T _
      rw [symmDiff_comm]
  rw [sum_congr rfl h2, sum_const, card_powerset, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
  field_simp

/-- At unit masses the minimum tree mass of a nonempty mode is at least `1`. -/
theorem one_le_mmin {S : Finset (Finset V)} (hS : S.Nonempty) (hne : ∀ D ∈ S, D.Nonempty) :
    1 ≤ Potts.mmin (fun _ => (1 : ℝ)) S := by
  unfold Potts.mmin
  rw [dif_pos hS]
  refine le_inf' _ _ fun D hD => ?_
  unfold Potts.mass
  simp only [sum_const, nsmul_eq_mul, mul_one]
  exact_mod_cast (hne D hD).card_pos

/-- On one tree cube: the unit-mass pair operator is dominated by the
projection onto the nonconstant modes. -/
theorem modes_le (L : V → Finset ℕ) (f : (V → ℕ) → ℝ) (x : V → ℕ) :
    ∑ S ∈ (Potts.trees G L x a b).powerset,
        Potts.hat G L f x a b S * Potts.hat G L f x a b S / Potts.mmin (fun _ => 1) S ≤
      ∑ S ∈ (Potts.trees G L x a b).powerset,
        Potts.hat G L f x a b S * Potts.hat G L f x a b S -
        Potts.hat G L f x a b ∅ * Potts.hat G L f x a b ∅ := by
  have h : ∀ S ∈ (Potts.trees G L x a b).powerset,
      Potts.hat G L f x a b S * Potts.hat G L f x a b S / Potts.mmin (fun _ => 1) S ≤
        Potts.hat G L f x a b S * Potts.hat G L f x a b S -
          (if S = ∅ then Potts.hat G L f x a b S * Potts.hat G L f x a b S else 0) := by
    intro S hS
    split_ifs with h0
    · subst h0
      rw [CubeCalc.mmin_empty, div_zero, sub_self]
    · have hne : S.Nonempty := nonempty_iff_ne_empty.mpr h0
      have hm := one_le_mmin hne fun D hD =>
        (mem_trees_spec (mem_powerset.mp hS hD)).1
      rw [sub_zero]
      exact div_le_self (mul_self_nonneg _) hm
  refine (sum_le_sum h).trans_eq ?_
  rw [sum_sub_distrib, sum_ite_eq' _ _ (fun S => Potts.hat G L f x a b S * Potts.hat G L f x a b S),
    if_pos (empty_mem_powerset _)]

/-- **Pair comparison**: `⟨f, F_{ab} f⟩ ≤ ⟨f, (I - A_{ab}) f⟩` in counting measure on
proper `q`-colorings, for the unit-mass pair operator of the forest generator. -/
theorem pair_energy_le (hab : a ≠ b) (ha : a < q) (hb : b < q) (f : (V → ℕ) → ℝ) :
    ∑ x ∈ Ω G (unifList q), f x * Potts.pairOp G (unifList q) (fun _ => 1) f x a b ≤
      ∑ x ∈ Ω G (unifList q), f x * (f x - pairAvg G a b f x) := by
  set L : V → Finset ℕ := unifList q with hL
  rw [Potts.energy_pair G L (fun _ => 1) f f hab]
  -- Parseval on each tree cube.
  have h1 : ∀ x ∈ Ω G L, ∑ S ∈ (Potts.trees G L x a b).powerset,
      Potts.hat G L f x a b S * Potts.hat G L f x a b S / Potts.mmin (fun _ => 1) S ≤
        (∑ T ∈ (Potts.trees G L x a b).powerset, (fun y => f y ^ 2) (Potts.flip x a b T)) /
          2 ^ (Potts.trees G L x a b).card - Potts.hat G L f x a b ∅ ^ 2 := by
    intro x _
    have hpar := cube_parseval (H := G) (L := L) (x := x) (a := a) (b := b) f f
    have e : (∑ T ∈ (Potts.trees G L x a b).powerset, (fun y => f y ^ 2) (Potts.flip x a b T)) /
        2 ^ (Potts.trees G L x a b).card =
        ∑ S ∈ (Potts.trees G L x a b).powerset,
          Potts.hat G L f x a b S * Potts.hat G L f x a b S := by
      simp only [sq]
      rw [hpar, mul_div_cancel_left₀ _ (by positivity)]
    rw [e, sq]
    exact modes_le L f x
  have h2 := sum_le_sum h1
  rw [sum_sub_distrib, ← Potts.sum_cube hab (fun y => f y ^ 2)] at h2
  -- `Σ (A f)^2 ≤ Σ (B f)^2`.
  have h3 : ∑ x ∈ Ω G L, pairAvg G a b f x ^ 2 ≤ ∑ x ∈ Ω G L, Potts.hat G L f x a b ∅ ^ 2 := by
    have := sum_pairAvg_sq_le (G := G) ha hb (fun y => Potts.hat G L f y a b ∅)
    simpa only [pairAvg_hat_empty] using this
  rw [pair_dirichlet_eq ha hb]
  linarith

theorem pairs_subset_wskPairs (q : ℕ) : Potts.pairs (unifList (V := V) q) ⊆ wskPairs q := by
  intro p hp
  simp only [Potts.pairs, Potts.palette, mem_filter, mem_product, mem_biUnion, mem_univ,
    true_and, unifList, mem_range] at hp
  obtain ⟨⟨⟨_, h1⟩, ⟨_, h2⟩⟩, h3⟩ := hp
  exact mem_wskPairs.mpr ⟨h1, h2, h3⟩

/-- **Generator comparison**: `⟨f, F f⟩ ≤ Σ_{a<b<q} ⟨f, (I - A_{ab}) f⟩` in counting
measure, for the unit-mass forest generator `F` of the hard instance `G` with
lists `range q`. -/
theorem gen_energy_le (f : (V → ℕ) → ℝ) :
    ∑ x ∈ Ω G (unifList q), f x * Potts.gen G (unifList q) (fun _ => 1) f x ≤
      ∑ p ∈ wskPairs q, ∑ x ∈ Ω G (unifList q), f x * (f x - pairAvg G p.1 p.2 f x) := by
  unfold Potts.gen
  simp only [mul_sum]
  rw [sum_comm]
  refine (sum_le_sum fun p hp => pair_energy_le (q := q) ?_ ?_ ?_ f).trans ?_
  · exact (pair_ne_lt (pairs_subset_wskPairs q hp)).1
  · exact (pair_ne_lt (pairs_subset_wskPairs q hp)).2.1
  · exact (pair_ne_lt (pairs_subset_wskPairs q hp)).2.2
  refine sum_le_sum_of_subset_of_nonneg (pairs_subset_wskPairs q) fun p hp _ => ?_
  obtain ⟨-, ha, hb⟩ := pair_ne_lt hp
  exact pair_dirichlet_nonneg ha hb f

end

end Potts.WSK
