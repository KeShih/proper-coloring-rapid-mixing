import Endpoint.External.DiscoveryProcess

/-! # Successful tests, `explore:tested`

Each direct stage tests at most `q` positions per user of its parent, each
large-incidence stage at most `λ_∂ q / ξ` positions, and a successful bin
`ℓ` of the superblock `i` has at least `s_{iℓ} ≥ Q |V_{iℓ}| / q` hits. Hits of
different successful stages are disjoint users of discovered non-root
blocks. Hence the positions tested at successful stages, and so the sets
`V_β^*`, number at most `(1 + λ_∂/ξ + 1/Q) q W ≤ 3 q W`.
-/

open Finset

namespace Endpoint.External.Discovery

open Endpoint.External.Fine Endpoint.Explore

variable {W : Type*} [Fintype W] [DecidableEq W]

namespace Explorer

variable {G : SimpleGraph W} [DecidableRel G.Adj] {q : ℕ} (E : Explorer G q)

include E in
/-- Each vertex has fewer than `q` neighbours. -/
private theorem degree_le (v : W) : G.degree v ≤ q := by
  have := E.F.degree v
  omega

/-- A direct stage tests at most `q` positions per user. -/
theorem direct_card (β : Fin E.F.N ⊕ W) (us : Finset W) :
    (E.testSet β us Stage.direct).card ≤ q * us.card := by
  have hsub : E.testSet β us Stage.direct ⊆ us.biUnion fun u => G.neighborFinset u := by
    intro v hv
    simp only [testSet, mem_filter] at hv
    obtain ⟨u, hu, hadj⟩ := hv.2.2
    exact mem_biUnion.mpr ⟨u, hu, (SimpleGraph.mem_neighborFinset _ _ _).mpr hadj⟩
  refine (card_le_card hsub).trans (card_biUnion_le.trans ?_)
  refine (sum_le_sum fun u _ => ?_).trans (le_of_eq (by rw [sum_const, smul_eq_mul, mul_comm]))
  rw [SimpleGraph.card_neighborFinset_eq_degree]
  exact E.degree_le u

/-- Symmetric double counting of the edges between two sets. -/
private theorem edgesTo_comm (A B : Finset W) : edgesTo G A B = edgesTo G B A := by
  have h := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := A) (t := B) (r := G.Adj)
  simp only [bipartiteAbove, bipartiteBelow] at h
  unfold edgesTo degIn
  have h1 : ∀ a, G.neighborFinset a ∩ B = B.filter (G.Adj a) := fun a => by
    ext x; simp [SimpleGraph.mem_neighborFinset, and_comm]
  have h2 : ∀ b, G.neighborFinset b ∩ A = A.filter (fun a => G.Adj a b) := fun b => by
    ext x; simp [SimpleGraph.mem_neighborFinset, and_comm, G.adj_comm]
  simp only [h1, h2]
  exact h

/-- `λ_∂ > 0`. -/
private theorem lam_pos : 0 < E.lam := by
  unfold lam
  have := E.F.ηpos
  have := E.F.χpos
  positivity

/-- A large-incidence stage tests at most `λ_∂ q / ξ` positions. -/
theorem large_card (i : Fin E.F.N) : ((E.largeSet i).card : ℝ) ≤ E.lam * q / E.ξ := by
  have hξ := E.ξpos
  have hlam := E.lam_pos
  rcases Nat.eq_zero_or_pos (E.largeSet i).card with h0 | hpos
  · rw [h0, Nat.cast_zero]; positivity
  obtain ⟨v0, -⟩ := card_pos.mp hpos
  have hq2 : 2 ≤ q := by have := E.F.degree v0; omega
  have hq : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hsub : E.largeSet i ⊆ (E.F.Y i)ᶜ := by
    intro v hv
    simp only [largeSet, mem_filter, sb, mem_union, not_or] at hv
    exact mem_compl.mpr hv.2.1.1
  have hsum : E.ξ * q * (E.largeSet i).card ≤ E.lam * q ^ 2 := by
    calc E.ξ * q * (E.largeSet i).card = ∑ _v ∈ E.largeSet i, E.ξ * q := by
          rw [sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ v ∈ E.largeSet i, (E.d i v : ℝ) :=
          sum_le_sum fun v hv => (mem_filter.mp hv).2.2.le
      _ ≤ ∑ v ∈ (E.F.Y i)ᶜ, (E.d i v : ℝ) :=
          sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => Nat.cast_nonneg _
      _ = (edgesTo G (E.F.Y i) (E.F.Y i)ᶜ : ℝ) := by
          rw [edgesTo_comm, edgesTo, Nat.cast_sum]; rfl
      _ ≤ E.lam * q ^ 2 := E.F.boundary i
  rw [le_div_iff₀ hξ]
  nlinarith

/-- A bin with at least `s_{iℓ}` hits has `|V_{iℓ}| ≤ q · hits / Q`, and `ℓ + 1 ≤ hits`. -/
theorem bin_card (i : Fin E.F.N) (ℓ n : ℕ) (hn : E.need (Sum.inl i) (Stage.bin ℓ) ≤ n) :
    ((E.binSet i ℓ).card : ℝ) ≤ q * n / E.Q ∧ ℓ + 1 ≤ n := by
  have hQ := E.Qge
  have hn' : E.thresh i ℓ ≤ n := le_trans (le_max_right _ _) hn
  have hc : E.Q * ((E.binSet i ℓ).card / (q : ℝ) + ℓ + 1) ≤ n :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr hn')
  have hnn : (0 : ℝ) ≤ (E.binSet i ℓ).card / (q : ℝ) := by positivity
  refine ⟨?_, ?_⟩
  · rcases Nat.eq_zero_or_pos q with hq0 | hq
    · have he : E.binSet i ℓ = ∅ := by
        refine eq_empty_of_forall_notMem fun v hv => ?_
        simp only [binSet, mem_filter, hq0, Nat.cast_zero, zero_div, mul_zero] at hv
        have := hv.2.2.2
        have h0 : (E.d i v : ℝ) ≤ 0 := le_trans this (min_le_left _ _)
        linarith [hv.2.2.1]
      simp only [he, card_empty, Nat.cast_zero]
      exact div_nonneg (by positivity) (by linarith)
    · have hq' : (0 : ℝ) < q := by exact_mod_cast hq
      rw [le_div_iff₀ (by linarith), ← div_le_iff₀' hq', mul_div_right_comm, mul_comm]
      have : E.Q * ((E.binSet i ℓ).card / (q : ℝ)) ≤
          E.Q * ((E.binSet i ℓ).card / (q : ℝ) + ℓ + 1) :=
        mul_le_mul_of_nonneg_left (by linarith [(Nat.cast_nonneg ℓ : (0:ℝ) ≤ ℓ)]) (by linarith)
      linarith
  · have h1 : ((ℓ : ℝ) + 1) ≤ n := by nlinarith
    exact_mod_cast h1

/-- Every test set lies in the core. -/
private theorem testSet_sub_core (β : Fin E.F.N ⊕ W) (us : Finset W) (σ : Stage) :
    E.testSet β us σ ⊆ E.core := by
  cases σ with
  | direct => exact filter_subset _ _
  | large => cases β <;> simp only [testSet, largeSet] <;>
      first | exact filter_subset _ _ | exact empty_subset _
  | bin ℓ => cases β <;> simp only [testSet, binSet] <;>
      first | exact filter_subset _ _ | exact empty_subset _

/-- The specification of a logged stage, by membership. -/
private theorem log_mem (X : W → ℕ) (j : W) {r : StageRec E.F.N W} (hr : r ∈ E.log X j) :
    r.tested ⊆ E.testSet r.parent (E.usersIn X r.parent) r.stage ∧
    r.hits = r.tested.filter (E.IsUser X) ∧
    r.children = E.order.filter (fun γ => decide (∃ v ∈ r.hits, E.blk v = γ)) ∧
    E.need r.parent r.stage ≤ r.hits.card := by
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hr
  obtain ⟨h1, h2, h3, h4⟩ := E.log_spec X j k hk
  refine ⟨?_, h2, h3, h4⟩
  rw [h1]
  exact filter_subset _ _

/-- A hit of a logged stage is a core user whose block is a child of the stage. -/
private theorem hit_child (X : W → ℕ) (j : W) {r : StageRec E.F.N W} (hr : r ∈ E.log X j)
    {v : W} (hv : v ∈ r.hits) : E.blk v ∈ r.children ∧ v ∈ E.core ∧ E.IsUser X v := by
  obtain ⟨h1, h2, h3, -⟩ := E.log_mem X j hr
  rw [h2, mem_filter] at hv
  refine ⟨?_, E.testSet_sub_core _ _ _ (h1 hv.1), hv.2⟩
  rw [h3, List.mem_filter]
  refine ⟨E.complete _, ?_⟩
  rw [h2]
  exact decide_eq_true ⟨v, mem_filter.mpr hv, rfl⟩

/-- The parent of a logged stage has been discovered. -/
private theorem parent_mem (X : W → ℕ) (j : W) {r : StageRec E.F.N W} (hr : r ∈ E.log X j) :
    r.parent ∈ E.found X j := by
  rw [E.log_grouped X j] at hr
  obtain ⟨β, hβ, hr'⟩ := List.mem_flatMap.mp hr
  have h := (List.mem_filter.mp hr').2
  simp only [decide_eq_true_eq] at h
  rw [h]
  exact hβ

/-- The children of a logged stage have been discovered. -/
private theorem child_mem (X : W → ℕ) (j : W) {r : StageRec E.F.N W} (hr : r ∈ E.log X j)
    {γ : Fin E.F.N ⊕ W} (hγ : γ ∈ r.children) : γ ∈ E.found X j := by
  rw [E.found_eq X j]
  exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨r, hr, hγ⟩)

omit [Fintype W] in
/-- Sets keyed into pairwise disjoint lists have total size at most that of a common superset. -/
private theorem sum_card_le_of_keys {α B : Type*} (l : List α) (f : α → Finset W)
    (g : α → List B) (key : W → B) (hkey : ∀ a ∈ l, ∀ v ∈ f a, key v ∈ g a)
    (hnd : (l.flatMap g).Nodup) (T : Finset W) (hT : ∀ a ∈ l, f a ⊆ T) :
    (l.map fun a => (f a).card).sum ≤ T.card := by
  induction l generalizing T with
  | nil => simp
  | cons a l ih =>
    rw [List.flatMap_cons, List.nodup_append] at hnd
    have hdisj : ∀ b ∈ l, Disjoint (f b) (f a) := by
      intro b hb
      refine disjoint_left.mpr fun v hvb hva => ?_
      have h1 := hkey a List.mem_cons_self v hva
      have h2 := hkey b (List.mem_cons_of_mem _ hb) v hvb
      exact hnd.2.2 _ h1 _ (List.mem_flatMap.mpr ⟨b, hb, h2⟩) rfl
    have hTa := hT a List.mem_cons_self
    have h1 := ih (fun b hb => hkey b (List.mem_cons_of_mem _ hb)) hnd.2.1 (T \ f a)
      (fun b hb => subset_sdiff.mpr ⟨hT b (List.mem_cons_of_mem _ hb), hdisj b hb⟩)
    rw [card_sdiff_of_subset hTa] at h1
    have h2 := card_le_card hTa
    simp only [List.map_cons, List.sum_cons]
    omega

/-- The hits of the successful stages are pairwise disjoint users of discovered
blocks other than the root; together with the root users they number at most `W`. -/
theorem hits_sum (X : W → ℕ) {j : W} (hj : j ∈ E.core) :
    ((E.log X j).map fun r => r.hits.card).sum + (E.usersIn X (E.blk j)).card ≤ E.Wc X j := by
  have hnd := E.found_nodup X j
  rw [E.found_eq X j, List.nodup_cons] at hnd
  obtain ⟨hroot, hnd⟩ := hnd
  have hβj := (E.blk_mem hj).1
  have hjf : E.blk j ∈ E.found X j := by rw [E.found_eq X j]; exact List.mem_cons_self
  have hRoot : E.usersIn X (E.blk j) ⊆ E.RU X j := fun v hv =>
    mem_biUnion.mpr ⟨E.blk j, List.mem_toFinset.mpr hjf, hv⟩
  have key := sum_card_le_of_keys (E.log X j) (fun r => r.hits) (fun r => r.children) E.blk
    (fun r hr v hv => (E.hit_child X j hr hv).1) hnd (E.RU X j \ E.usersIn X (E.blk j)) ?_
  · rw [card_sdiff_of_subset hRoot] at key
    have := card_le_card hRoot
    unfold Wc
    omega
  · intro r hr v hv
    obtain ⟨hc, hcore, hu⟩ := E.hit_child X j hr hv
    have hvb := (E.blk_mem hcore).2
    refine mem_sdiff.mpr ⟨?_, ?_⟩
    · exact mem_biUnion.mpr ⟨E.blk v, List.mem_toFinset.mpr (E.child_mem X j hr hc),
        mem_filter.mpr ⟨hvb, hu⟩⟩
    · intro hv'
      have hv'' := (mem_filter.mp hv').1
      have heq := E.blk_eq hβj hv''
      rw [heq] at hc
      exact hroot (List.mem_flatMap.mpr ⟨r, hr, hc⟩)

/-- The successful stages need at most `W` hits in total. -/
theorem need_sum (X : W → ℕ) {j : W} (hj : j ∈ E.core) :
    ((E.log X j).map fun r => E.need r.parent r.stage).sum ≤ E.Wc X j := by
  have h1 : ((E.log X j).map fun r => E.need r.parent r.stage).sum ≤
      ((E.log X j).map fun r => r.hits.card).sum :=
    List.sum_le_sum fun r hr => (E.log_mem X j hr).2.2.2
  have h2 := E.hits_sum X hj
  omega

/-- All positions tested at successful stages lie in the core. -/
theorem tested_core (X : W → ℕ) (j : W) : E.tested X j ⊆ E.core := by
  intro v hv
  obtain ⟨r, hr, hvr⟩ := (mem_filter.mp hv).2
  exact E.testSet_sub_core _ _ _ ((E.log_mem X j hr).1 hvr)

/-- The positions tested at a successful bin (empty for other stages). -/
private def binPart {N : ℕ} (r : StageRec N W) : Finset W :=
  match r.stage with
  | Stage.bin _ => r.tested
  | _ => ∅

/-- A union along a list has at most the summed size. -/
private theorem card_filter_exists_le {α : Type*} (l : List α) (f : α → Finset W) :
    (univ.filter fun v => ∃ r ∈ l, v ∈ f r).card ≤ (l.map fun r => (f r).card).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have he : (univ.filter fun v => ∃ r ∈ a :: l, v ∈ f r) =
        f a ∪ univ.filter fun v => ∃ r ∈ l, v ∈ f r := by
      ext v; simp
    rw [he, List.map_cons, List.sum_cons]
    exact (card_union_le _ _).trans (Nat.add_le_add_left ih _)

/-- A termwise bound on list sums, cast to the reals. -/
private theorem list_sum_cast_le {α : Type*} (l : List α) (f g : α → ℕ) (c : ℝ)
    (h : ∀ a ∈ l, (f a : ℝ) ≤ c * g a) :
    (((l.map f).sum : ℕ) : ℝ) ≤ c * (((l.map g).sum : ℕ) : ℝ) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, Nat.cast_add, mul_add]
    have h1 := h a List.mem_cons_self
    have h2 := ih fun b hb => h b (List.mem_cons_of_mem _ hb)
    linarith

/-- A successful bin tests at most `q · hits / Q` positions. -/
private theorem binPart_card (X : W → ℕ) (j : W) {r : StageRec E.F.N W} (hr : r ∈ E.log X j) :
    ((binPart r).card : ℝ) ≤ q / E.Q * r.hits.card := by
  obtain ⟨h1, -, -, h4⟩ := E.log_mem X j hr
  have hQ : (0 : ℝ) < E.Q := by linarith [E.Qge]
  have hnn : (0 : ℝ) ≤ q / E.Q * r.hits.card :=
    mul_nonneg (div_nonneg (Nat.cast_nonneg _) hQ.le) (Nat.cast_nonneg _)
  rcases r with ⟨parent, stage, tested, hits, children⟩
  simp only at h1 h4 hnn ⊢
  cases stage with
  | bin ℓ =>
    simp only [binPart]
    cases parent with
    | inl i =>
      have hb := (E.bin_card i ℓ hits.card h4).1
      have hc := card_le_card h1
      calc (tested.card : ℝ) ≤ (E.binSet i ℓ).card := by exact_mod_cast hc
        _ ≤ q * hits.card / E.Q := hb
        _ = _ := by ring
    | inr w =>
      have he : tested = ∅ := subset_empty.mp h1
      simpa [he] using hnn
  | direct => simpa [binPart] using hnn
  | large => simpa [binPart] using hnn

/-- `explore:tested`, in terms of all tested positions. -/
theorem tested_card (X : W → ℕ) {j : W} (hj : j ∈ E.core) (hX : E.IsUser X j) :
    ((E.tested X j).card : ℝ) ≤ (1 + E.lam / E.ξ + 1 / E.Q) * q * E.Wc X j := by
  have hξ := E.ξpos
  have hQ : (0 : ℝ) < E.Q := by linarith [E.Qge]
  have hlam := E.lam_pos
  set D := (E.RU X j).biUnion fun u => G.neighborFinset u with hD
  set L := (E.U X j).biUnion fun β => E.testSet β ∅ Stage.large with hL
  set B := univ.filter fun v => ∃ r ∈ E.log X j, v ∈ binPart r with hB
  have hsub : E.tested X j ⊆ D ∪ L ∪ B := by
    intro v hv
    obtain ⟨r, hr, hvr⟩ := (mem_filter.mp hv).2
    have hp := E.parent_mem X j hr
    have h1 := (E.log_mem X j hr).1 hvr
    rcases r with ⟨parent, stage, tested, hits, children⟩
    simp only at h1 hp hvr
    cases stage with
    | direct =>
      simp only [testSet, mem_filter] at h1
      obtain ⟨u, hu, hadj⟩ := h1.2.2
      refine mem_union_left _ (mem_union_left _ (mem_biUnion.mpr ⟨u, ?_, ?_⟩))
      · exact mem_biUnion.mpr ⟨parent, List.mem_toFinset.mpr hp, hu⟩
      · exact (SimpleGraph.mem_neighborFinset _ _ _).mpr hadj
    | large =>
      refine mem_union_left _ (mem_union_right _
        (mem_biUnion.mpr ⟨parent, List.mem_toFinset.mpr hp, ?_⟩))
      cases parent with
      | inl i => exact h1
      | inr w => exact h1
    | bin ℓ =>
      refine mem_union_right _ (mem_filter.mpr ⟨mem_univ _, _, hr, ?_⟩)
      simpa [binPart] using hvr
  have hDc : (D.card : ℝ) ≤ q * E.Wc X j := by
    have : D.card ≤ q * (E.RU X j).card := by
      refine card_biUnion_le.trans ?_
      refine (sum_le_sum fun u _ => ?_).trans
        (le_of_eq (by rw [sum_const, smul_eq_mul, mul_comm]))
      rw [SimpleGraph.card_neighborFinset_eq_degree]
      exact E.degree_le u
    exact_mod_cast this
  have hLc : (L.card : ℝ) ≤ E.lam * q / E.ξ * E.Wc X j := by
    have h1 : (L.card : ℝ) ≤ ∑ β ∈ E.U X j, ((E.testSet β ∅ Stage.large).card : ℝ) := by
      exact_mod_cast card_biUnion_le
    have h2 : ∀ β, ((E.testSet β ∅ Stage.large).card : ℝ) ≤ E.lam * q / E.ξ := by
      intro β
      cases β with
      | inl i => exact E.large_card i
      | inr w => simp only [testSet, card_empty, Nat.cast_zero]; positivity
    have h3 := (E.m_le X hj hX).1
    have h4 : ((E.U X j).card : ℝ) ≤ E.Wc X j := by exact_mod_cast h3
    calc (L.card : ℝ) ≤ ∑ β ∈ E.U X j, E.lam * q / E.ξ :=
          h1.trans (sum_le_sum fun β _ => h2 β)
      _ = (E.U X j).card * (E.lam * q / E.ξ) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ E.Wc X j * (E.lam * q / E.ξ) := mul_le_mul_of_nonneg_right h4 (by positivity)
      _ = _ := by ring
  have hBc : (B.card : ℝ) ≤ q / E.Q * E.Wc X j := by
    have h1 := card_filter_exists_le (E.log X j) binPart
    have h2 := list_sum_cast_le (E.log X j) (fun r => (binPart r).card) (fun r => r.hits.card)
      (q / E.Q) (fun r hr => E.binPart_card X j hr)
    have h3 := E.hits_sum X hj
    have h4 : ((((E.log X j).map fun r => r.hits.card).sum : ℕ) : ℝ) ≤ E.Wc X j :=
      Nat.cast_le.mpr (by omega)
    calc (B.card : ℝ) ≤ ((((E.log X j).map fun r => (binPart r).card).sum : ℕ) : ℝ) :=
          Nat.cast_le.mpr h1
      _ ≤ _ := h2
      _ ≤ _ := mul_le_mul_of_nonneg_left h4 (div_nonneg (Nat.cast_nonneg _) hQ.le)
  have htot : ((E.tested X j).card : ℝ) ≤ D.card + L.card + B.card := by
    have := (card_le_card hsub).trans ((card_union_le _ _).trans
      (Nat.add_le_add_right (card_union_le _ _) _))
    exact_mod_cast this
  calc ((E.tested X j).card : ℝ)
      ≤ q * E.Wc X j + E.lam * q / E.ξ * E.Wc X j + q / E.Q * E.Wc X j := by linarith
    _ = _ := by field_simp

/-- The sets `V_β^*` of distinct core blocks are disjoint. -/
private theorem vstar_pd (X : W → ℕ) (j : W) :
    Set.PairwiseDisjoint (E.coreBlocks : Set (Fin E.F.N ⊕ W)) (E.Vstar X j) := by
  intro β hβ β' hβ' hne
  exact Disjoint.mono inter_subset_right inter_subset_right (E.bset_disjoint hβ hβ' hne)

/-- `explore:tested`: `Σ_β |V_β^*| / q ≤ (1 + λ_∂/ξ + 1/Q) W`. -/
theorem Vstar_sum (X : W → ℕ) {j : W} (hj : j ∈ E.core) (hX : E.IsUser X j) :
    (∑ β ∈ E.coreBlocks, ((E.Vstar X j β).card : ℝ)) ≤
      (1 + E.lam / E.ξ + 1 / E.Q) * q * E.Wc X j := by
  rw [← Nat.cast_sum, ← card_biUnion (E.vstar_pd X j)]
  refine le_trans ?_ (E.tested_card X hj hX)
  exact_mod_cast card_le_card (biUnion_subset.mpr fun β _ => inter_subset_left)

/-- `explore:tested` in the form `≤ 3 q W`, once `λ_∂ ≤ ξ`. -/
theorem tested_three (X : W → ℕ) {j : W} (hj : j ∈ E.core) (hX : E.IsUser X j)
    (hlam : E.lam ≤ E.ξ) : (E.tested X j).card ≤ 3 * q * E.Wc X j := by
  have h := E.tested_card X hj hX
  have hξ := E.ξpos
  have hQ := E.Qge
  have h1 : E.lam / E.ξ ≤ 1 := (div_le_one hξ).mpr hlam
  have h2 : 1 / E.Q ≤ 1 := (div_le_one (by linarith)).mpr hQ
  have h3 : (1 + E.lam / E.ξ + 1 / E.Q) * q * E.Wc X j ≤ 3 * q * E.Wc X j := by
    have : (0 : ℝ) ≤ q * E.Wc X j := by positivity
    rw [mul_assoc, mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith) this
  have : ((E.tested X j).card : ℝ) ≤ ((3 * q * E.Wc X j : ℕ) : ℝ) := by
    push_cast; linarith
  exact_mod_cast this

/-- The sets `V_β^*` of distinct core blocks are disjoint. -/
theorem Vstar_disjoint (X : W → ℕ) (j : W) :
    Set.PairwiseDisjoint (E.coreBlocks : Set (Fin E.F.N ⊕ W)) (E.Vstar X j) := by
  exact E.vstar_pd X j

end Explorer

end Endpoint.External.Discovery
