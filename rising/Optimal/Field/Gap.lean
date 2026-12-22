import Potts.Sampling.Gap
import SpareOne.Connectivity

/-! # Poincaré inequality with no blanks

The flag with exactly the zero-factor edges hard has positive prior. Its
instance is the whole support and has a spare color at every vertex.
Tree-flip connectivity then identifies the kernel of the averaged energy.
-/

open Finset ColoringFiveQuarters Potts Potts.Sampling

noncomputable section
namespace Optimal.Field

variable {V : Type*} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj] {β : Sym2 V → ℝ}
  {A : V → Finset ℕ} {p : ℕ} {w : V → ℝ}

private theorem treeFlip_as_flip {x y : V → ℕ} (hx : x ∈ Ω G A) (hy : y ∈ Ω G A)
    (h : Endpoint.Pinning.TreeFlip G univ x y) :
    ∃ a b : ℕ, ∃ D : Finset V, D ∈ trees G A x a b ∧ flip x a b {D} = y := by
  let D := Endpoint.Pinning.changed univ x y
  have hc (i : V) : i ∈ D ↔ x i ≠ y i := by simp [D, Endpoint.Pinning.changed]
  obtain ⟨⟨i, hi⟩⟩ := h.1.connected.nonempty
  have hxp := (mem_Ω_iff _ _ _).mp hx
  have hyp := (mem_Ω_iff _ _ _).mp hy
  have hpair : ∀ j ∈ D, (x j = x i ∧ y j = y i) ∨ (x j = y i ∧ y j = x i) :=
    fun j hj => h.2 i hi j hj
  refine ⟨x i, y i, D, CubeCalc.mem_trees_of_active ⟨subset_univ _, h.1, ?_, ?_⟩, ?_⟩
  · intro j hj
    rcases hpair j hj with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
    · exact ⟨Or.inl h₁, h₁ ▸ hxp.1 j, h₂ ▸ hyp.1 j⟩
    · exact ⟨Or.inr h₁, h₂ ▸ hyp.1 j, h₁ ▸ hxp.1 j⟩
  · intro k hk j hkj hj
    by_contra hjD
    have hxy : x j = y j := not_ne_iff.mp (mt (hc j).mpr hjD)
    have hx' := hxp.2 k j hkj
    have hy' := hyp.2 k j hkj
    rcases hpair k hk with h₁ | h₁ <;> omega
  · funext j
    rw [CubeCalc.flip_apply]
    by_cases hj : j ∈ D
    · rw [if_pos ⟨D, mem_singleton_self D, hj⟩]
      rcases hpair j hj with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
      · rw [h₁, h₂, Equiv.swap_apply_left]
      · rw [h₁, h₂, Equiv.swap_apply_right]
    · rw [if_neg (by simpa using hj)]
      exact not_ne_iff.mp (mt (hc j).mpr hj)

private theorem prior_pos_zeroEdges
    (hβ : ∀ e ∈ G.edgeFinset, 0 ≤ β e ∧ β e ≤ 1) :
    0 < prior G β 0 (G.edgeFinset.filter (fun e => β e = 0), ∅) := by
  simp only [prior, notMem_empty, if_false, Pi.zero_apply, sub_zero, prod_const_one, mul_one]
  refine prod_pos fun e he => ?_
  split_ifs with h
  · rw [(mem_filter.mp h).2, sub_zero]
    exact one_pos
  · exact lt_of_le_of_ne (hβ e he).1 (fun heq => h (mem_filter.mpr ⟨he, heq.symm⟩))

theorem supp_eq_zeroEdges (hA : ∀ i, A i ⊆ range p)
    (hβ : ∀ e ∈ G.edgeFinset, 0 ≤ β e ∧ β e ≤ 1) :
    supp G β 0 A p = Ω (hard (G.edgeFinset.filter (fun e => β e = 0))) A := by
  let S := G.edgeFinset.filter (fun e => β e = 0)
  have hS : S ⊆ G.edgeFinset := filter_subset _ _
  have hF : (S, (∅ : Finset V)) ∈ flags G := mem_product.mpr ⟨mem_powerset.mpr hS, mem_univ _⟩
  have hL : flagList A p ∅ = A := by ext i; simp [flagList]
  change supp G β 0 A p = Ω (hard S) A
  conv => rhs; rw [← hL]
  ext x
  refine ⟨fun hx => ?_, mem_supp_of_inst hβ (by simp) hF (prior_pos_zeroEdges hβ)⟩
  obtain ⟨hxs, hwx⟩ := mem_filter.mp hx
  rw [weight_eq_potts G β 0 A p hA, FlagAvg.potts_of_mem G β 0 A p hxs] at hwx
  refine (mem_inst_iff G A p hA (S, ∅) hS x).mpr ⟨hxs, ?_, disjoint_left.mpr ?_⟩
  · intro i hi
    have hz : (∏ v ∈ blanks p x, (0 : V → ℝ) v) = 0 := prod_eq_zero hi rfl
    rw [hz, zero_mul] at hwx
    exact (lt_irrefl _ hwx).elim
  · intro e he heS
    have heβ : β e = 0 := (mem_filter.mp heS).2
    rw [prod_eq_zero he heβ, mul_zero] at hwx
    exact lt_irrefl _ hwx

private theorem zeroEdges_spare (hβ : ∀ e ∈ G.edgeFinset, 0 ≤ β e ∧ β e ≤ 1)
    (hsp : ∀ i, 0 < effSpare G β A i) (i : V) :
    (hard (G.edgeFinset.filter (fun e => β e = 0))).degree i + 1 ≤ (A i).card := by
  let S := G.edgeFinset.filter (fun e => β e = 0)
  have hS : S ⊆ G.edgeFinset := filter_subset _ _
  have hd : ((hard S).degree i : ℝ) < (A i).card := by
    rw [FlagAvg.degree_hard G hS]
    refine lt_of_le_of_lt ?_ (sub_pos.mp (hsp i))
    refine sum_le_sum fun e he => ?_
    split_ifs with h
    · rw [(mem_filter.mp h).2, sub_zero]
    · have heG := SimpleGraph.mem_edgeFinset.mpr ((SimpleGraph.mem_incidenceFinset _ _ _).mp he).1
      exact sub_nonneg.mpr (hβ _ heG).2
  exact_mod_cast hd

private theorem ker_const (hA : ∀ i, A i ⊆ range p)
    (hβ : ∀ e ∈ G.edgeFinset, 0 ≤ β e ∧ β e ≤ 1)
    (hw : ∀ i, 0 < w i) (hsp : ∀ i, 0 < effSpare G β A i)
    (f : (V → ℕ) → ℝ) (h0 : dirichlet G β 0 A p w f = 0) :
    ∃ c, ∀ x ∈ supp G β 0 A p, f x = c := by
  rw [supp_eq_zeroEdges hA hβ]
  let S := G.edgeFinset.filter (fun e => β e = 0)
  have hS : S ⊆ G.edgeFinset := filter_subset _ _
  have hF : (S, (∅ : Finset V)) ∈ flags G := mem_product.mpr ⟨mem_powerset.mpr hS, mem_univ _⟩
  have hL : flagList A p ∅ = A := by ext i; simp [flagList]
  have hinv : ∀ x ∈ Ω (hard S) A, ∀ y ∈ Ω (hard S) A,
      Endpoint.Pinning.TreeFlip (hard S) univ x y → f x = f y := by
    intro x hx y hy ht
    obtain ⟨a, b, D, hD, rfl⟩ := treeFlip_as_flip hx hy ht
    rw [← hL] at hx hD
    exact (dirichlet_kernel G β 0 A p hA hβ (by simp) hw h0 hF (prior_pos_zeroEdges hβ)
      hx hD).symm
  by_cases hn : (Ω (hard S) A).Nonempty
  · obtain ⟨x₀, hx₀⟩ := hn
    exact ⟨f x₀, fun _ hx => SpareOne.constant_on_colorings (zeroEdges_spare hβ hsp)
      f hinv hx hx₀⟩
  · exact ⟨0, fun x hx => (hn ⟨x,hx⟩).elim⟩

/-- Weighted Poincaré inequality for lists with positive effective spare. -/
theorem poincare_supp (hA : ∀ i, A i ⊆ range p)
    (hβ : ∀ e ∈ G.edgeFinset, 0 ≤ β e ∧ β e ≤ 1)
    (hw : ∀ i, 0 < w i) (hsp : ∀ i, 0 < effSpare G β A i)
    (hs : ∀ i, Movable A 0 i → w i ≤ effSpare G β A i) (f : (V → ℕ) → ℝ) :
    (∑ x ∈ supp G β 0 A p, weight G β 0 A p x * f x ^ 2) -
      (∑ x ∈ supp G β 0 A p, weight G β 0 A p x * f x) ^ 2 /
        (∑ x ∈ supp G β 0 A p, weight G β 0 A p x) ≤ 2 * dirichlet G β 0 A p w f := by
  have hlam : ∀ v, 0 ≤ (0 : V → ℝ) v ∧ (0 : V → ℝ) v ≤ 1 := by simp
  have hdir : ∀ g : (V → ℕ) → ℝ, dirichlet G β 0 A p w g =
      ∑ x ∈ supp G β 0 A p, g x * avgGen G β 0 A p w g x :=
    fun g => sum_states_eq_sum_supp hβ hlam _ g g
  rw [hdir, ← one_mul (_ - _)]
  refine poincare_of_gap (supp G β 0 A p) (weight G β 0 A p)
    (fun x hx => (mem_filter.mp hx).2) (avgGen G β 0 A p w)
    (fun f g x => avgGen_add _ f g x) (fun c f x => avgGen_smul _ c f x)
    (fun f g hfg x _ => avgGen_local hβ hlam _ hfg x) ?_ ?_ ?_ one_pos ?_ f
  · intro f g
    rw [← sum_states_eq_sum_supp hβ hlam, ← sum_states_eq_sum_supp hβ hlam,
      dirichlet_symm G β 0 A p hA]
  · intro g
    rw [← hdir]
    exact dirichlet_nonneg G β 0 A p hA hβ hlam hw g
  · intro g hg
    rw [← hdir] at hg
    exact ker_const hA hβ hw hsp g hg
  · intro g
    have h := averaged_gap G β 0 A p hA hβ hlam hw zero_le_one
      (fun i hi => by simpa using hs i hi) g
    rw [hdir] at h
    refine h.trans_eq ?_
    congr 1
    unfold genNormSq supp
    rw [sum_filter]
    refine sum_congr rfl fun x _ => ?_
    split_ifs with hx
    · rfl
    · have h0 : weight G β 0 A p x = 0 :=
        le_antisymm (not_lt.mp hx) (weight_nonneg G β 0 A p hβ hlam x)
      rw [avgGen_eq_zero_of_weight G β 0 A p hβ hlam _ g h0]
      simp

end Optimal.Field
