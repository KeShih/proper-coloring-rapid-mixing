import Potts.Hardness.Ports.AsymDefs

/-! # Layer (ii), §5 helpers: realizing a simple configuration as a gadget

Helpers for `exists_stage` (`Potts/Hardness/Ports/AsymStage.lean`), PORTS §5.

* Relabelling a graph along an equivalence `f : V ≃ W` preserves `pottsZ`, `termW`,
  regularity, bipartiteness, the cut graph and the far-ports condition.
* For a simple configuration `σ` (`IsSimpleCfg`), `cfgGraph σ` is bipartite and
  `Δ`-regular, its edges are in bijection with the stubs (`stubEdge_injective`), so
  `pottsZ (cfgGraph σ) = cfgZ σ` and `termW` of the deficient copy `cutCfg σ e` equals
  `defW σ e`; `DistinctEnds` gives injectivity of the marks.
-/

open Finset Filter Topology
open scoped Classical

namespace Potts.Hardness.Ports.AsymStage

open Potts.Hardness Potts.Hardness.Ports

noncomputable section

variable {n Δ q d m : ℕ} {B : ℝ}

/-! ### Generic: weights and relabeling -/

section Generic

variable {V W : Type*} [Fintype V] [Fintype W]

omit [Fintype V] in
theorem edgeK_eq_ite' (B : ℝ) (x : V → Fin q) (e : Sym2 V) :
    edgeK B x e = if monoB x e = true then B else 1 := by
  induction e using Sym2.ind with
  | h a b =>
    by_cases hab : x a = x b
    · simp [edgeK_mk, monoB, K, hab]
    · simp [edgeK_mk, monoB, K, hab]

theorem pottsZ_eq_sum_weight' (H : SimpleGraph V) :
    pottsZ q B H = ∑ x : V → Fin q, weight B H x := by
  unfold pottsZ
  refine Finset.sum_congr rfl fun x _ => ?_
  unfold weight monoCount
  rw [Finset.prod_congr rfl (fun e _ => edgeK_eq_ite' B x e), Finset.prod_ite,
    Finset.prod_const, Finset.prod_const_one, mul_one]

omit [Fintype V] [Fintype W] in
theorem map_equiv_adj (f : V ≃ W) (G : SimpleGraph V) (a b : V) :
    (G.map f).Adj (f a) (f b) ↔ G.Adj a b :=
  (SimpleGraph.Iso.map f G).map_adj_iff

theorem weight_map_equiv (f : V ≃ W) (G : SimpleGraph V) (z : W → Fin q) :
    weight B (G.map f) z = weight B G (z ∘ f) := by
  unfold weight
  refine Finset.prod_nbij' (Sym2.map f.symm) (Sym2.map f) ?_ ?_ ?_ ?_ ?_
  · intro e he
    induction e using Sym2.ind with
    | h a b =>
      obtain ⟨a, rfl⟩ := f.surjective a
      obtain ⟨b, rfl⟩ := f.surjective b
      have he' : s(f a, f b) ∈ (G.map f).edgeSet := SimpleGraph.mem_edgeFinset.1 (by convert he)
      rw [SimpleGraph.mem_edgeSet, map_equiv_adj] at he'
      simpa [SimpleGraph.mem_edgeFinset] using he'
  · intro e he
    induction e using Sym2.ind with
    | h a b =>
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at he
      have h' : s(f a, f b) ∈ (G.map f).edgeSet := by
        rw [SimpleGraph.mem_edgeSet, map_equiv_adj]; exact he
      rw [Sym2.map_mk]
      convert SimpleGraph.mem_edgeFinset.2 h'
  · intro e _
    simp [Sym2.map_map]
  · intro e _
    simp [Sym2.map_map]
  · intro e _
    induction e using Sym2.ind with
    | h a b =>
      obtain ⟨a, rfl⟩ := f.surjective a
      obtain ⟨b, rfl⟩ := f.surjective b
      simp [edgeK_mk]

theorem pottsZ_map_equiv (f : V ≃ W) (G : SimpleGraph V) :
    pottsZ q B (G.map f) = pottsZ q B G := by
  rw [pottsZ_eq_sum_weight', pottsZ_eq_sum_weight']
  simp only [weight_map_equiv]
  exact Fintype.sum_equiv (Equiv.arrowCongr f (Equiv.refl _)).symm _ _ fun z => rfl

theorem termW_map_equiv (f : V ≃ W) (H : SimpleGraph V) (L R : Fin m → V)
    (τ : Fin m → Fin q × Fin q) :
    termW B (H.map f) (f ∘ L) (f ∘ R) τ = termW B H L R τ := by
  unfold termW
  simp only [weight_map_equiv]
  exact Fintype.sum_equiv (Equiv.arrowCongr f (Equiv.refl _)).symm _ _ fun z => rfl

theorem regular_map_equiv (f : V ≃ W) {G : SimpleGraph V} {k : ℕ}
    (hG : G.IsRegularOfDegree k) : (G.map f).IsRegularOfDegree k := by
  intro w
  obtain ⟨v, rfl⟩ := f.surjective w
  convert ((SimpleGraph.Iso.map f G).degree_eq v).trans (hG v)
  rfl

omit [Fintype V] [Fintype W] in
theorem colorable_map_equiv (f : V ≃ W) {G : SimpleGraph V} {k : ℕ}
    (hG : G.Colorable k) : (G.map f).Colorable k :=
  SimpleGraph.Colorable.of_hom (SimpleGraph.Iso.map f G).symm.toHom hG

omit [Fintype V] [Fintype W] in
theorem cut_map_equiv (f : V ≃ W) (G : SimpleGraph V) (L R : Fin m → V) :
    cut (G.map f) (f ∘ L) (f ∘ R) = (cut G L R).map f := by
  ext a b
  obtain ⟨a, rfl⟩ := f.surjective a
  obtain ⟨b, rfl⟩ := f.surjective b
  rw [map_equiv_adj]
  unfold cut
  rw [SimpleGraph.deleteEdges_adj, SimpleGraph.deleteEdges_adj, map_equiv_adj]
  apply and_congr_right fun _ => not_congr ?_
  simp only [Set.mem_range, Function.comp]
  refine exists_congr fun u => ?_
  have hinj : Function.Injective (Sym2.map f) := Sym2.map.injective f.injective
  constructor
  · intro h
    apply hinj
    simpa [Sym2.map_mk] using h
  · intro h
    rw [← Sym2.map_mk, ← Sym2.map_mk, h]

theorem mark_comp {X Y : Type*} (f : X → Y) (L R : Fin m → X) :
    mark (f ∘ L) (f ∘ R) = f ∘ mark L R := by
  funext p
  obtain ⟨u, b⟩ := p
  cases b <;> rfl

omit [Fintype V] [Fintype W] in
theorem far_map_equiv (f : V ≃ W) (G : SimpleGraph V) (L R : Fin m → V)
    (hfar : ∀ p p' : Fin m × Bool, p ≠ p' →
      ¬ (cut G L R).Adj (mark L R p) (mark L R p') ∧
      ∀ w, ¬ ((cut G L R).Adj (mark L R p) w ∧ (cut G L R).Adj w (mark L R p'))) :
    ∀ p p' : Fin m × Bool, p ≠ p' →
      ¬ (cut (G.map f) (f ∘ L) (f ∘ R)).Adj (mark (f ∘ L) (f ∘ R) p)
          (mark (f ∘ L) (f ∘ R) p') ∧
      ∀ w, ¬ ((cut (G.map f) (f ∘ L) (f ∘ R)).Adj (mark (f ∘ L) (f ∘ R) p) w ∧
        (cut (G.map f) (f ∘ L) (f ∘ R)).Adj w (mark (f ∘ L) (f ∘ R) p')) := by
  intro p p' hpp
  rw [cut_map_equiv, mark_comp]
  refine ⟨fun h => (hfar p p' hpp).1 ?_, fun w hw => (hfar p p' hpp).2 (f.symm w) ?_⟩
  · simpa only [Function.comp, map_equiv_adj] using h
  · obtain ⟨w, rfl⟩ := f.surjective w
    simp only [Function.comp, map_equiv_adj, Equiv.symm_apply_apply] at hw ⊢
    exact hw

end Generic

/-! ### The configuration graph -/

theorem cfgGraph_adj_iff (σ : Cfg n Δ) (a b : Fin n ⊕ Fin n) :
    (cfgGraph σ).Adj a b ↔ a ≠ b ∧
      ((∃ s : Fin n × Fin Δ, a = .inl s.1 ∧ b = .inr (σ s).1) ∨
        ∃ s : Fin n × Fin Δ, b = .inl s.1 ∧ a = .inr (σ s).1) := by
  rw [cfgGraph, SimpleGraph.fromRel_adj]

theorem cfgGraph_adj (σ : Cfg n Δ) (s : Fin n × Fin Δ) :
    (cfgGraph σ).Adj (.inl s.1) (.inr (σ s).1) :=
  (cfgGraph_adj_iff σ _ _).2 ⟨Sum.inl_ne_inr, Or.inl ⟨s, rfl, rfl⟩⟩

theorem cfgGraph_colorable (σ : Cfg n Δ) : (cfgGraph σ).Colorable 2 := by
  refine ⟨SimpleGraph.Coloring.mk (fun v => if v.isLeft then (0 : Fin 2) else 1)
    fun {a b} hab => ?_⟩
  rw [cfgGraph_adj_iff] at hab
  obtain ⟨-, ⟨s, rfl, rfl⟩ | ⟨s, rfl, rfl⟩⟩ := hab <;> simp

theorem cfg_eq_of_simple {σ : Cfg n Δ} (hs : IsSimpleCfg σ) {s t : Fin n × Fin Δ}
    (h1 : s.1 = t.1) (h2 : (σ s).1 = (σ t).1) : s = t := by
  obtain ⟨v, k⟩ := s
  obtain ⟨v', k'⟩ := t
  simp only at h1
  subst h1
  by_contra hne
  have hkk : k ≠ k' := fun h => hne (by rw [h])
  exact hs v k k' hkk h2

theorem cfgGraph_regular {σ : Cfg n Δ} (hs : IsSimpleCfg σ) :
    (cfgGraph σ).IsRegularOfDegree Δ := by
  intro v
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  rcases v with v | w
  · have hN : (cfgGraph σ).neighborFinset (.inl v) =
        univ.image (fun k : Fin Δ => (.inr (σ (v, k)).1 : Fin n ⊕ Fin n)) := by
      ext b
      simp only [SimpleGraph.mem_neighborFinset, cfgGraph_adj_iff, Finset.mem_image,
        Finset.mem_univ, true_and]
      constructor
      · rintro ⟨-, ⟨s, hs1, rfl⟩ | ⟨s, -, hs2⟩⟩
        · refine ⟨s.2, ?_⟩
          rw [Sum.inl.inj hs1]
        · exact absurd hs2 Sum.inl_ne_inr
      · rintro ⟨k, rfl⟩
        exact ⟨Sum.inl_ne_inr, Or.inl ⟨(v, k), rfl, rfl⟩⟩
    rw [hN, Finset.card_image_of_injective _ ?_, Finset.card_univ, Fintype.card_fin]
    intro k k' hkk
    by_contra hne
    exact hs v k k' hne (Sum.inr.inj hkk)
  · have hN : (cfgGraph σ).neighborFinset (.inr w) =
        univ.image (fun k : Fin Δ => (.inl (σ.symm (w, k)).1 : Fin n ⊕ Fin n)) := by
      ext b
      simp only [SimpleGraph.mem_neighborFinset, cfgGraph_adj_iff, Finset.mem_image,
        Finset.mem_univ, true_and]
      constructor
      · rintro ⟨-, ⟨s, hs1, -⟩ | ⟨s, rfl, hs2⟩⟩
        · exact absurd hs1.symm Sum.inl_ne_inr
        · refine ⟨(σ s).2, ?_⟩
          have : ((w, (σ s).2) : Fin n × Fin Δ) = σ s := by
            rw [Sum.inr.inj hs2]
          rw [this, Equiv.symm_apply_apply]
      · rintro ⟨k, rfl⟩
        refine ⟨Sum.inr_ne_inl, Or.inr ⟨σ.symm (w, k), rfl, ?_⟩⟩
        rw [Equiv.apply_symm_apply]
    rw [hN, Finset.card_image_of_injective _ ?_, Finset.card_univ, Fintype.card_fin]
    intro k k' hkk
    have h1 : (σ.symm (w, k)).1 = (σ.symm (w, k')).1 := Sum.inl.inj hkk
    have h2 : (σ (σ.symm (w, k))).1 = (σ (σ.symm (w, k'))).1 := by
      simp only [Equiv.apply_symm_apply]
    have := cfg_eq_of_simple hs h1 h2
    have := congrArg (fun s => (σ s).2) this
    simpa using this

/-- The edge of a stub. -/
def stubEdge (σ : Cfg n Δ) (s : Fin n × Fin Δ) : Sym2 (Fin n ⊕ Fin n) :=
  s(.inl s.1, .inr (σ s).1)

theorem stubEdge_injective {σ : Cfg n Δ} (hs : IsSimpleCfg σ) :
    Function.Injective (stubEdge σ) := by
  intro s t hst
  unfold stubEdge at hst
  rw [Sym2.eq_iff] at hst
  rcases hst with ⟨h1, h2⟩ | ⟨h1, -⟩
  · exact cfg_eq_of_simple hs (Sum.inl.inj h1) (Sum.inr.inj h2)
  · exact absurd h1 Sum.inl_ne_inr

theorem mem_edgeSet_cfgGraph (σ : Cfg n Δ) (e : Sym2 (Fin n ⊕ Fin n)) :
    e ∈ (cfgGraph σ).edgeSet ↔ ∃ s, stubEdge σ s = e := by
  induction e using Sym2.ind with
  | h a b =>
    rw [SimpleGraph.mem_edgeSet, cfgGraph_adj_iff]
    constructor
    · rintro ⟨-, ⟨s, rfl, rfl⟩ | ⟨s, rfl, rfl⟩⟩
      · exact ⟨s, rfl⟩
      · exact ⟨s, Sym2.eq_swap⟩
    · rintro ⟨s, hs⟩
      unfold stubEdge at hs
      rw [Sym2.eq_iff] at hs
      rcases hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨Sum.inl_ne_inr, Or.inl ⟨s, rfl, rfl⟩⟩
      · exact ⟨Sum.inr_ne_inl, Or.inr ⟨s, rfl, rfl⟩⟩

theorem weight_cutCfg {σ : Cfg n Δ} (hs : IsSimpleCfg σ) (e : Fin m → Fin n × Fin Δ)
    (z : Fin n ⊕ Fin n → Fin q) :
    weight B (cutCfg σ e) z =
      ∏ s ∈ univ.filter (fun s => s ∉ Set.range e), K B (z (.inl s.1)) (z (.inr (σ s).1)) := by
  unfold weight
  have hE : (cutCfg σ e).edgeFinset =
      (univ.filter (fun s => s ∉ Set.range e)).image (stubEdge σ) := by
    ext x
    rw [SimpleGraph.mem_edgeFinset, cutCfg, cut, SimpleGraph.edgeSet_deleteEdges,
      Set.mem_sdiff, mem_edgeSet_cfgGraph, Finset.mem_image]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_range]
    constructor
    · rintro ⟨⟨s, rfl⟩, hnot⟩
      refine ⟨s, fun ⟨u, hu⟩ => hnot ⟨u, ?_⟩, rfl⟩
      rw [← hu]; rfl
    · rintro ⟨s, hs', rfl⟩
      refine ⟨⟨s, rfl⟩, fun ⟨u, hu⟩ => hs' ⟨u, stubEdge_injective hs ?_⟩⟩
      exact hu
  rw [hE, Finset.prod_image fun s _ t _ hst => stubEdge_injective hs hst]
  rfl

theorem pottsZ_cfgGraph {σ : Cfg n Δ} (hs : IsSimpleCfg σ) :
    pottsZ q B (cfgGraph σ) = cfgZ q B σ := by
  have hcut : cutCfg σ (Fin.elim0 : Fin 0 → Fin n × Fin Δ) = cfgGraph σ := by
    unfold cutCfg cut
    convert SimpleGraph.deleteEdges_empty (G := cfgGraph σ)
    ext x
    simp only [Set.mem_range, Set.mem_empty_iff_false, iff_false, not_exists]
    exact fun u => Fin.elim0 u
  rw [pottsZ_eq_sum_weight', ← hcut]
  simp only [weight_cutCfg hs]
  unfold cfgZ cfgWeight
  rw [← Fintype.sum_prod_type']
  refine Finset.sum_equiv (Equiv.sumArrowEquivProdArrow _ _ _) (by simp) fun z _ => ?_
  refine Finset.prod_congr ?_ fun s _ => rfl
  ext s
  simp

theorem termW_cutCfg {σ : Cfg n Δ} (hs : IsSimpleCfg σ) (e : Fin m → Fin n × Fin Δ)
    (τ : Fin m → Fin q × Fin q) :
    termW B (cutCfg σ e) (fun u => .inl (portL e u)) (fun u => .inr (portR σ e u)) τ =
      defW B σ e τ := by
  unfold termW defW
  simp only [weight_cutCfg hs]
  rw [← Fintype.sum_prod_type']
  refine Finset.sum_equiv (Equiv.sumArrowEquivProdArrow _ _ _) (by simp) fun z _ => ?_
  by_cases hc : TermOK σ e τ (Equiv.sumArrowEquivProdArrow _ _ _ z).1
    (Equiv.sumArrowEquivProdArrow _ _ _ z).2
  · rw [if_pos hc, if_pos (by exact hc)]
    rfl
  · rw [if_neg hc, if_neg (by exact hc)]

theorem mark_injective_of_distinct {σ : Cfg n Δ} {e : Fin m → Fin n × Fin Δ}
    (hD : DistinctEnds σ e) :
    Function.Injective (mark (fun u => (.inl (portL e u) : Fin n ⊕ Fin n))
      (fun u => .inr (portR σ e u))) := by
  rintro ⟨u, b⟩ ⟨u', b'⟩ h
  cases b <;> cases b' <;> simp only [mark, Bool.false_eq_true, if_false, if_true,
    Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq] at h
  · rw [hD.1 h]
  · rw [hD.2 h]

end

end Potts.Hardness.Ports.AsymStage
