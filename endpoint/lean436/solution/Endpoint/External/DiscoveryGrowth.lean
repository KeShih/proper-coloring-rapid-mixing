import Endpoint.External.DiscoveryOffered
import Endpoint.External.DiscoveryPattern
import Endpoint.Explore

/-! # The discovery records as a `Growth` (Steps 1–2 of `explore:tail`)

The layers of the growth are the prefixes `cut n` of the actual records of
the marked colourings; the parent of a prefix is the prefix with one event
less. The cost of a (partial) record is
`κ(W) · Π_{nodes} price · Π_{consumed events} adj`, where
`κ(W) = δ^{-k₀} 2^W e^{-(u-1) W}` is the outside factor, `price` (Section
`DiscoveryHit`) includes the allowances for all future stages of each node,
and a consumed successful stage gives back its allowance (`adj`:
`exp(-Σ_{users} L_v)` for a direct stage, `e^{-1}` for a large-incidence
stage) or pays its trigger (`e^{-need}` for a bin).

* `layer_local`: extending a prefix by the children of a successful stage
  multiplies the cost by `adj` times the prices of the children (equality);
* `layer_allowance`: the prices of all possible children of a stage (blocks
  other than the parent with a support hitting its test set) sum to at most
  `Σ_{users} L_v`, `1`, or `need` respectively (`offered_sum` with
  `hit_block`, and `test_direct`, `test_large`, `test_bin`);
* `final_cost`: the product bound of `eq:support` for the discovered blocks,
  times `2^W`, is at most the cost of the complete record;
* `layer0_sum`: the roots cost at most `2 δ^{-k₀} max(e²(D_0 B_u + 1), R)` in
  total, by `root_block` and the pattern count (`Endpoint.Explore.pattern_sum`).
-/

open Finset

namespace Endpoint.External.Discovery

open Endpoint.External.Fine Endpoint.Explore

variable {W : Type*} [Fintype W] [DecidableEq W]

namespace Explorer

variable {G : SimpleGraph W} [DecidableRel G.Adj] {q : ℕ} (E : Explorer G q) (K : Constants)

/-- The outside factor `κ(W) = δ^{-k₀} 2^W e^{-(u-1) W}`. -/
noncomputable def κ (w : ℕ) : ℝ :=
  (K.δ E.F.η)⁻¹ ^ K.k0 * 2 ^ w * Real.exp (-(K.u - 1) * w)

/-- The factor of a consumed successful stage of the block `β` with support `z`. -/
noncomputable def adj (β : Fin E.F.N ⊕ W) (z : Finset W × Finset W) : Stage → ℝ
  | Stage.direct => Real.exp (-∑ v ∈ rows z, E.Lc K v)
  | Stage.large => Real.exp (-1)
  | Stage.bin ℓ => Real.exp (-(E.need β (Stage.bin ℓ) : ℝ))

/-- The factor of event `k` of a record (one unless it is a successful stage). -/
noncomputable def evAdj (r : Record E.F.N W) (k : ℕ) : ℝ :=
  match r.eventAt k with
  | some (σ, (β, z)) => E.adj K β z σ
  | none => 1

/-- The cost of a (partial) record. -/
noncomputable def cost (r : Record E.F.N W) : ℝ :=
  E.κ K r.total * (r.nodes.map fun nd => E.price K nd.1 nd.2).prod *
    ((List.range r.steps).map (E.evAdj K r)).prod

/-- The possible children of the next event of a record. -/
noncomputable def offeredAt (r : Record E.F.N W) : Finset (Node E.F.N W) :=
  match r.eventAt r.steps with
  | some (σ, (β, z)) => E.offered β z σ
  | none => ∅

/-- The layers: prefixes of the records of the marked colourings. -/
noncomputable def layer (j : W) (n : ℕ) : Finset (Record E.F.N W) :=
  (E.marked j).image fun X => (E.fullRecord X j).cut n

/-- The offered children at layer `n`. -/
noncomputable def gOffered (n : ℕ) (p : Record E.F.N W) : Finset (Node E.F.N W) :=
  if p.steps = n then E.offeredAt p else ∅

/-- The factor `A` at layer `n`. -/
noncomputable def gA (n : ℕ) (p : Record E.F.N W) : ℝ :=
  if p.steps = n then E.cost K p * E.evAdj K p n else E.cost K p

/-- The product bound of `eq:support` for the discovered blocks of a record. -/
noncomputable def Bnodes (r : Record E.F.N W) : ℝ := (r.nodes.map fun nd => E.wtB K nd.1 nd.2).prod

/-- The index of the final layer. -/
noncomputable def nF (j : W) : ℕ := (E.marked j).sup fun X => (E.pattern X j).length

variable {E K}

private theorem kids_append (l₁ l₂ : List Event) : kids (l₁ ++ l₂) = kids l₁ + kids l₂ := by
  induction l₁ with
  | nil => simp [kids]
  | cons e l ih =>
    cases e with
    | finish => simp only [List.cons_append, kids, ih]
    | add σ c => simp only [List.cons_append, kids, ih]; omega

private theorem kids_take_le (l : List Event) {n m : ℕ} (h : n ≤ m) :
    kids (l.take n) ≤ kids (l.take m) := by
  have e : l.take m = l.take n ++ (l.take m).drop n := by
    conv_lhs => rw [← List.take_append_drop n (l.take m)]
    rw [List.take_take, min_eq_left h]
  rw [e, kids_append]
  omega

omit [Fintype W] [DecidableEq W] in
private theorem cut_cut {N : ℕ} (r : Record N W) {n m : ℕ} (h : n ≤ m) :
    (r.cut m).cut n = r.cut n := by
  obtain ⟨t, P, nodes, s⟩ := r
  simp only [Record.cut, List.take_take, Record.mk.injEq, true_and]
  refine ⟨?_, by omega⟩
  rw [min_eq_left]
  have := kids_take_le P h
  omega

private theorem flatMap_drop_take {α β : Type*} (L : List α) (f : α → List β) (m : ℕ)
    (hm : m < L.length) :
    ((L.flatMap f).drop ((L.take m).map fun a => (f a).length).sum).take (f L[m]).length =
      f L[m] := by
  have e : L.flatMap f = (L.take m).flatMap f ++ (f L[m] ++ (L.drop (m+1)).flatMap f) := by
    rw [← List.flatMap_cons, ← List.drop_eq_getElem_cons hm, ← List.flatMap_append,
      List.take_append_drop]
  rw [e, List.drop_left' (by rw [List.length_flatMap]), List.take_left' rfl]

private theorem prod_events (P : List Event) (F g : ℕ → ℝ)
    (hg : ∀ k (hk : k < P.length), g k = if isAdd P[k] then F ((P.take k).countP isAdd) else 1) :
    ((List.range P.length).map g).prod = ((List.range (P.countP isAdd)).map F).prod := by
  have key : ∀ n ≤ P.length, ((List.range n).map g).prod =
      ((List.range ((P.take n).countP isAdd)).map F).prod := by
    intro n hn
    induction n with
    | zero => simp
    | succ n ih =>
      have hn' : n < P.length := by omega
      rw [List.range_succ, List.map_append, List.prod_append, ih (by omega), List.take_add_one,
        List.getElem?_eq_getElem hn', Option.toList_some, List.countP_append]
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
      rw [hg n hn']
      cases h : isAdd P[n]
      · simp [h]
      · simp [h, List.range_succ]
  simpa using key P.length le_rfl

private theorem range_dite {α : Type*} (l : List α) (f : α → ℝ) :
    ((List.range l.length).map fun m => if h : m < l.length then f l[m] else 1).prod =
      (l.map f).prod := by
  congr 1
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp only [List.getElem_map, List.getElem_range]
  rw [dif_pos (by simpa using h2)]

private theorem list_prod_flatMap {α γ : Type*} (L : List α) (f : α → List γ) (g : γ → ℝ) :
    ((L.flatMap f).map g).prod = (L.map fun a => ((f a).map g).prod).prod := by
  induction L with
  | nil => simp
  | cons a L ih => simp [List.flatMap_cons, List.prod_append, ih]

private theorem list_sum_flatMap {α γ : Type*} (L : List α) (f : α → List γ) (g : γ → ℕ) :
    ((L.flatMap f).map g).sum = (L.map fun a => ((f a).map g).sum).sum := by
  induction L with
  | nil => simp
  | cons a L ih => simp [List.flatMap_cons, List.sum_append, ih]

private theorem prod_exp_neg {α : Type*} (l : List α) (f : α → ℕ) :
    (l.map fun x => Real.exp (-(f x : ℝ))).prod = Real.exp (-((l.map f).sum : ℝ)) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.map_cons, List.prod_cons, ih, List.map_cons, List.sum_cons, ← Real.exp_add]
    push_cast
    ring_nf

private theorem sublist_prod {α : Type*} {S L : List α} (h : S.Sublist L) (a b c : α → ℝ)
    (ha : ∀ x, 1 ≤ a x) (hb : ∀ x, 0 ≤ b x) (hc : ∀ x, 0 ≤ c x)
    (hab : ∀ x, c x ≤ a x * b x) :
    (S.map c).prod ≤ (L.map a).prod * (S.map b).prod := by
  have hpa : ∀ L' : List α, 0 ≤ (L'.map a).prod := fun L' =>
    List.prod_nonneg fun x hx => by
      obtain ⟨y, -, rfl⟩ := List.mem_map.mp hx
      linarith [ha y]
  have hpb : ∀ L' : List α, 0 ≤ (L'.map b).prod := fun L' =>
    List.prod_nonneg fun x hx => by
      obtain ⟨y, -, rfl⟩ := List.mem_map.mp hx
      exact hb y
  have hpc : ∀ L' : List α, 0 ≤ (L'.map c).prod := fun L' =>
    List.prod_nonneg fun x hx => by
      obtain ⟨y, -, rfl⟩ := List.mem_map.mp hx
      exact hc y
  induction h with
  | slnil => simp
  | @cons l₁ l₂ x _ ih =>
    rw [List.map_cons, List.prod_cons]
    refine ih.trans ?_
    have := mul_nonneg (hpa l₂) (hpb l₁)
    nlinarith [ha x]
  | cons_cons x _ ih =>
    simp only [List.map_cons, List.prod_cons]
    calc c x * (List.map c _).prod ≤ (a x * b x) * ((List.map a _).prod * (List.map b _).prod) :=
          mul_le_mul (hab x) ih (hpc _) (mul_nonneg (by linarith [ha x]) (hb x))
      _ = _ := by ring


omit [Fintype W] [DecidableEq W] in
private theorem rec_ext {N : ℕ} {r r' : Record N W} (h1 : r.total = r'.total)
    (h2 : r.pattern = r'.pattern) (h3 : r.nodes = r'.nodes) (h4 : r.steps = r'.steps) : r = r' := by
  obtain ⟨⟩ := r
  obtain ⟨⟩ := r'
  simp only at h1 h2 h3 h4
  subst h1 h2 h3 h4
  rfl

private theorem pairs_eq {α β : Type*} [DecidableEq α] [DecidableEq β] {O c c' : List α}
    (hO : O.Nodup) (hc : c.Sublist O) (hc' : c'.Sublist O) (f g : α → β)
    (h : (c.map fun x => (x, f x)).toFinset = (c'.map fun x => (x, g x)).toFinset) :
    c.map (fun x => (x, f x)) = c'.map (fun x => (x, g x)) := by
  have hcc : c = c' := by
    have h1 : c.toFinset = c'.toFinset := by
      ext x
      simp only [List.mem_toFinset]
      constructor
      · intro hx
        have hm : (x, f x) ∈ (c'.map fun x => (x, g x)).toFinset := by
          rw [← h]
          simp only [List.mem_toFinset, List.mem_map]
          exact ⟨x, hx, rfl⟩
        simp only [List.mem_toFinset, List.mem_map, Prod.mk.injEq] at hm
        obtain ⟨y, hy, rfl, -⟩ := hm
        exact hy
      · intro hx
        have hm : (x, g x) ∈ (c.map fun x => (x, f x)).toFinset := by
          rw [h]
          simp only [List.mem_toFinset, List.mem_map]
          exact ⟨x, hx, rfl⟩
        simp only [List.mem_toFinset, List.mem_map, Prod.mk.injEq] at hm
        obtain ⟨y, hy, rfl, -⟩ := hm
        exact hy
    exact (hO.perm_iff_eq_of_sublist hc hc').mp
      (List.perm_of_nodup_nodup_toFinset_eq (hO.sublist hc) (hO.sublist hc') h1)
  subst hcc
  apply List.map_congr_left
  intro x hx
  have hm : (x, f x) ∈ (c.map fun x => (x, g x)).toFinset := by
    rw [← h]
    simp only [List.mem_toFinset, List.mem_map]
    exact ⟨x, hx, rfl⟩
  simp only [List.mem_toFinset, List.mem_map, Prod.mk.injEq] at hm
  obtain ⟨y, -, rfl, hy⟩ := hm
  rw [hy]

private theorem cut_nodes (X : W → ℕ) (j : W) (m : ℕ) :
    ((E.fullRecord X j).cut m).nodes =
      ((E.found X j).take (1 + kids ((E.pattern X j).take m))).map fun β => (β, E.label X β) := by
  simp only [Record.cut, fullRecord]
  rw [List.map_take]

private theorem cut_steps (X : W → ℕ) (j : W) (m : ℕ) :
    ((E.fullRecord X j).cut m).steps = min m (E.pattern X j).length := rfl

private theorem cut_total (X : W → ℕ) (j : W) (m : ℕ) :
    ((E.fullRecord X j).cut m).total = E.Wc X j := rfl

private theorem cut_pattern (X : W → ℕ) (j : W) (m : ℕ) :
    ((E.fullRecord X j).cut m).pattern = E.pattern X j := rfl

private theorem kids_le_found (X : W → ℕ) (j : W) (n : ℕ) :
    1 + kids ((E.pattern X j).take n) ≤ (E.found X j).length := by
  rw [← E.nodes_length X j]
  have h := kids_take_le (E.pattern X j) (le_max_left n (E.pattern X j).length)
  rw [List.take_of_length_le (le_max_right _ _)] at h
  omega

private theorem log_tested (X : W → ℕ) (j : W) {r : StageRec E.F.N W} (hr : r ∈ E.log X j) :
    r.tested ⊆ E.testSet r.parent (E.usersIn X r.parent) r.stage := by
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hr
  rw [(E.log_spec X j k hk).1]
  exact filter_subset _ _

private theorem log_children (X : W → ℕ) (j : W) {r : StageRec E.F.N W} (hr : r ∈ E.log X j) :
    r.children.Sublist E.order := by
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hr
  rw [(E.log_spec X j k hk).2.2.1]
  exact List.filter_sublist

private theorem testSet_sub (β : Fin E.F.N ⊕ W) (us : Finset W) (σ : Stage) :
    E.testSet β us σ ⊆ E.core := by
  cases σ with
  | direct => exact filter_subset _ _
  | large =>
    cases β with
    | inl i => exact filter_subset _ _
    | inr _ => exact empty_subset _
  | bin ℓ =>
    cases β with
    | inl i => exact filter_subset _ _
    | inr _ => exact empty_subset _

/-- The effect of one pattern event on the discovered blocks. -/
private theorem step_data (X : W → ℕ) (j : W) {n : ℕ} (hn : n < (E.pattern X j).length) :
    ((E.pattern X j)[n] = Event.finish ∧
      kids ((E.pattern X j).take (n + 1)) = kids ((E.pattern X j).take n)) ∨
    ∃ rec ∈ E.log X j, ∃ e : ℕ,
      (E.pattern X j)[n] = Event.add rec.stage e ∧
      (E.found X j).take (1 + kids ((E.pattern X j).take (n + 1))) =
        (E.found X j).take (1 + kids ((E.pattern X j).take n)) ++ rec.children ∧
      (E.found X j)[cur ((E.pattern X j).take n)]? = some rec.parent ∧
      cur ((E.pattern X j).take n) < 1 + kids ((E.pattern X j).take n) := by
  rcases E.event_log X j hn with h | ⟨hm, hev, hne, hk, hcur, hpar⟩
  · left
    refine ⟨h, ?_⟩
    rw [List.take_add_one, List.getElem?_eq_getElem hn, h, Option.toList_some, kids_append]
    simp [kids]
  · right
    refine ⟨_, List.getElem_mem hm, _, hev, ?_, hpar, hcur⟩
    have hc := List.length_pos_of_ne_nil hne
    have hk1 : kids ((E.pattern X j).take (n + 1)) = kids ((E.pattern X j).take n) +
        (E.log X j)[((E.pattern X j).take n).countP isAdd].children.length := by
      rw [List.take_add_one, List.getElem?_eq_getElem hn, hev, Option.toList_some, kids_append]
      simp only [kids]
      omega
    rw [hk1, ← add_assoc, List.take_add]
    congr 1
    rw [E.found_eq X j, hk, add_comm 1, List.drop_succ_cons]
    exact flatMap_drop_take _ _ _ hm

private theorem eventAt_cut (X : W → ℕ) (j : W) {k m : ℕ} (hkm : k ≤ m) :
    ((E.fullRecord X j).cut m).eventAt k = (E.fullRecord X j).eventAt k := by
  by_cases hk : k < (E.pattern X j).length
  · rcases E.step_data X j hk with ⟨h, -⟩ | ⟨rec, -, e, h, -, -, hcur⟩
    · simp [Record.eventAt, Record.cut, fullRecord, List.getElem?_eq_getElem hk, h]
    · simp only [Record.eventAt, Record.cut, fullRecord, List.getElem?_eq_getElem hk, h]
      rw [List.getElem?_take_of_lt]
      have := kids_take_le (E.pattern X j) hkm
      omega
  · have : (E.pattern X j)[k]? = none := List.getElem?_eq_none_iff.mpr (by omega)
    simp [Record.eventAt, Record.cut, fullRecord, this]

private theorem eventAt_full_add (X : W → ℕ) (j : W) {k : ℕ} (hk : k < (E.pattern X j).length)
    {rec : StageRec E.F.N W} {e : ℕ} (h : (E.pattern X j)[k] = Event.add rec.stage e)
    (hpar : (E.found X j)[cur ((E.pattern X j).take k)]? = some rec.parent) :
    (E.fullRecord X j).eventAt k = some (rec.stage, (rec.parent, E.label X rec.parent)) := by
  simp [Record.eventAt, fullRecord, List.getElem?_eq_getElem hk, h, List.getElem?_map, hpar]

omit [Fintype W] [DecidableEq W] in
private theorem eventAt_mem {N : ℕ} {r : Record N W} {k : ℕ} {σ : Stage} {nd : Node N W}
    (h : r.eventAt k = some (σ, nd)) : nd ∈ r.nodes := by
  unfold Record.eventAt at h
  split at h
  · obtain ⟨nd', h1, h2⟩ := Option.map_eq_some_iff.mp h
    cases h2
    exact List.mem_of_getElem? h1
  · cases h

private theorem newNodes_eq (X : W → ℕ) (j : W) {n : ℕ} (hn : n < (E.pattern X j).length)
    {D : List (Fin E.F.N ⊕ W)}
    (hfa : (E.found X j).take (1 + kids ((E.pattern X j).take (n + 1))) =
      (E.found X j).take (1 + kids ((E.pattern X j).take n)) ++ D) :
    ((E.fullRecord X j).cut (n + 1)).newNodes n = (D.map fun β => (β, E.label X β)).toFinset := by
  have hb := E.kids_le_found X j n
  unfold Record.newNodes
  rw [if_pos (by rw [cut_steps]; omega), cut_nodes, cut_pattern, hfa, List.map_append,
    List.drop_left' (by simp; omega)]

private theorem evAdj_cut (X : W → ℕ) (j : W) {k m : ℕ} (hkm : k ≤ m) :
    E.evAdj K ((E.fullRecord X j).cut m) k = E.evAdj K (E.fullRecord X j) k := by
  unfold evAdj
  rw [E.eventAt_cut X j hkm]

private theorem evAdj_none (X : W → ℕ) (j : W) {k : ℕ} (hk : (E.pattern X j).length ≤ k) :
    E.evAdj K (E.fullRecord X j) k = 1 := by
  have : (E.pattern X j)[k]? = none := List.getElem?_eq_none_iff.mpr hk
  simp [evAdj, Record.eventAt, fullRecord, this]

private theorem κ_nonneg (hK : Choice E K) (w : ℕ) : 0 ≤ E.κ K w := by
  unfold κ
  have := hK.δ_spec.1
  positivity

private theorem adj_pos (β : Fin E.F.N ⊕ W) (z : Finset W × Finset W) (σ : Stage) :
    0 < E.adj K β z σ := by
  cases σ <;> exact Real.exp_pos _

private theorem evAdj_pos (r : Record E.F.N W) (k : ℕ) : 0 < E.evAdj K r k := by
  unfold evAdj
  split
  · exact adj_pos _ _ _
  · exact one_pos

private theorem cost_nonneg (hK : Choice E K) (r : Record E.F.N W) : 0 ≤ E.cost K r := by
  unfold cost
  refine mul_nonneg (mul_nonneg (κ_nonneg hK _) (List.prod_nonneg ?_)) (List.prod_nonneg ?_)
  · intro x hx
    obtain ⟨nd, -, rfl⟩ := List.mem_map.mp hx
    exact (price_nonneg hK nd.1 nd.2).1
  · intro x hx
    obtain ⟨k, -, rfl⟩ := List.mem_map.mp hx
    exact (evAdj_pos _ _).le

/-- The allowance of a stage pays for its possible children. -/
private theorem adj_offered (hK : Choice E K) {β : Fin E.F.N ⊕ W} (hβ : β ∈ E.coreBlocks)
    {z : Finset W × Finset W} (hz : rows z ⊆ E.bset β) (σ : Stage) :
    E.adj K β z σ * Real.exp (∑ nd ∈ E.offered β z σ, E.price K nd.1 nd.2) ≤ 1 := by
  have hS := offered_sum hK hβ z σ
  have key : ∃ M : ℝ, E.adj K β z σ = Real.exp (-M) ∧
      ∑ v ∈ E.testSet β (rows z) σ, E.rr K v / q ≤ M := by
    cases σ with
    | direct => exact ⟨_, rfl, test_direct hK hβ hz⟩
    | large =>
      refine ⟨1, rfl, ?_⟩
      cases β with
      | inl i => exact test_large hK i
      | inr s => simp [testSet]
    | bin ℓ =>
      refine ⟨_, rfl, ?_⟩
      cases β with
      | inl i => exact test_bin hK i ℓ
      | inr s => simp [testSet]
  obtain ⟨M, hM, hT⟩ := key
  rw [hM, ← Real.exp_add]
  exact Real.exp_le_one_iff.mpr (by linarith)

theorem layer_prev (j : W) (n : ℕ) {r : Record E.F.N W} (hr : r ∈ E.layer j (n + 1)) :
    r.cut n ∈ E.layer j n := by
  obtain ⟨X, hX, rfl⟩ := mem_image.mp hr
  exact mem_image.mpr ⟨X, hX, (cut_cut _ (Nat.le_succ n)).symm⟩

/-- Siblings enter in the fixed order, so the set of children determines the extension. -/
theorem layer_uniq {j : W} (hj : j ∈ E.core) (n : ℕ) (p : Record E.F.N W) :
    Set.InjOn (fun r : Record E.F.N W => r.newNodes n)
      (↑((E.layer j (n + 1)).filter fun r => r.cut n = p) : Set (Record E.F.N W)) := by
  intro r hr r' hr' heq
  rw [coe_filter, Set.mem_ofPred_eq] at hr hr'
  obtain ⟨hr, hrp⟩ := hr
  obtain ⟨hr', hrp'⟩ := hr'
  obtain ⟨X, hX, rfl⟩ := mem_image.mp hr
  obtain ⟨X', hX', rfl⟩ := mem_image.mp hr'
  have hc : (E.fullRecord X j).cut n = (E.fullRecord X' j).cut n := by
    rw [← cut_cut _ (Nat.le_succ n), ← cut_cut (E.fullRecord X' j) (Nat.le_succ n), hrp, hrp']
  have hW : E.Wc X j = E.Wc X' j := congrArg Record.total hc
  have hP : E.pattern X j = E.pattern X' j := congrArg Record.pattern hc
  have hN := congrArg Record.nodes hc
  rw [cut_nodes, cut_nodes, ← hP] at hN
  simp only at heq
  apply rec_ext hW hP _ (by rw [cut_steps, cut_steps, hP])
  rw [cut_nodes, cut_nodes, ← hP]
  by_cases hn : n < (E.pattern X j).length
  · have hn' : n < (E.pattern X' j).length := hP ▸ hn
    rcases E.step_data X j hn with ⟨h, hk⟩ | ⟨rec, hrec, e, h, hfa, -, -⟩ <;>
      rcases E.step_data X' j hn' with ⟨h', hk'⟩ | ⟨rec', hrec', e', h', hfa', -, -⟩
    · rw [hk]
      exact hN
    · exfalso
      have g1 : (E.pattern X j)[n]? = some Event.finish := by rw [List.getElem?_eq_getElem hn, h]
      have g2 : (E.pattern X' j)[n]? = some (Event.add rec'.stage e') := by
        rw [List.getElem?_eq_getElem hn', h']
      rw [← hP, g1] at g2
      cases g2
    · exfalso
      have g1 : (E.pattern X j)[n]? = some (Event.add rec.stage e) := by
        rw [List.getElem?_eq_getElem hn, h]
      have g2 : (E.pattern X' j)[n]? = some Event.finish := by
        rw [List.getElem?_eq_getElem hn', h']
      rw [← hP, g1] at g2
      cases g2
    · have hnew := E.newNodes_eq X j hn hfa
      have hnew' := E.newNodes_eq X' j hn' hfa'
      rw [hnew, hnew'] at heq
      rw [← hP] at hfa'
      rw [hfa, hfa', List.map_append, List.map_append, hN]
      congr 1
      exact pairs_eq E.nodup (E.log_children X j hrec) (E.log_children X' j hrec') _ _ heq
  · have e1 : (E.pattern X j).take (n + 1) = (E.pattern X j).take n := by
      rw [List.take_of_length_le (by omega), List.take_of_length_le (by omega)]
    rw [e1]
    exact hN

/-- The actual children are among the possible ones. -/
theorem layer_avail {j : W} (hj : j ∈ E.core) (n : ℕ) {r : Record E.F.N W}
    (hr : r ∈ E.layer j (n + 1)) : r.newNodes n ⊆ E.gOffered n (r.cut n) := by
  obtain ⟨X, hX, rfl⟩ := mem_image.mp hr
  rw [cut_cut _ (Nat.le_succ n)]
  by_cases hs : ((E.fullRecord X j).cut (n + 1)).steps = n + 1
  swap
  · unfold Record.newNodes
    rw [if_neg hs]
    exact empty_subset _
  have hn : n < (E.pattern X j).length := by
    rw [cut_steps] at hs
    omega
  have hb := E.kids_le_found X j n
  rcases E.step_data X j hn with ⟨h, hk⟩ | ⟨rec, hrec, e, h, hfa, hpar, hcur⟩
  · have hfa : (E.found X j).take (1 + kids ((E.pattern X j).take (n + 1))) =
        (E.found X j).take (1 + kids ((E.pattern X j).take n)) ++ [] := by
      rw [hk, List.append_nil]
    rw [E.newNodes_eq X j hn hfa]
    simp
  · rw [E.newNodes_eq X j hn hfa]
    have hev : ((E.fullRecord X j).cut n).eventAt n =
        some (rec.stage, (rec.parent, E.label X rec.parent)) := by
      rw [E.eventAt_cut X j le_rfl]
      exact E.eventAt_full_add X j hn h hpar
    have hsteps : ((E.fullRecord X j).cut n).steps = n := by
      rw [cut_steps]
      omega
    unfold gOffered offeredAt
    rw [if_pos hsteps, hsteps, hev]
    intro x hx
    rw [List.mem_toFinset, List.mem_map] at hx
    obtain ⟨γ, hγ, rfl⟩ := hx
    obtain ⟨v, -, hvγ, hvt, hvu⟩ := E.child_hit X j hrec hγ
    have hvT := E.log_tested X j hrec hvt
    have hvc := E.testSet_sub _ _ _ hvT
    simp only [offered, mem_filter, mem_product, mem_univ, and_true]
    refine ⟨?_, ?_, v, ?_⟩
    · apply E.found_core X hj
      rw [E.found_eq X j]
      exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨rec, hrec, hγ⟩)
    · rintro rfl
      have hnd : ((E.found X j).take (1 + kids ((E.pattern X j).take (n + 1)))).Nodup :=
        (E.found_nodup X j).sublist (List.take_sublist _ _)
      rw [hfa, List.nodup_append] at hnd
      have hp : rec.parent ∈ (E.found X j).take (1 + kids ((E.pattern X j).take n)) := by
        apply List.mem_of_getElem?
        rw [List.getElem?_take_of_lt hcur]
        exact hpar
      exact hnd.2.2 _ hp _ hγ rfl
    · rw [mem_inter, rows_label, rows_label]
      refine ⟨mem_filter.mpr ⟨?_, hvu⟩, hvT⟩
      rw [← hvγ]
      exact (E.blk_mem hvc).2

theorem gA_nonneg (hK : Choice E K) (n : ℕ) (p : Record E.F.N W) : 0 ≤ E.gA K n p := by
  unfold gA
  split_ifs
  · exact mul_nonneg (cost_nonneg hK p) (evAdj_pos p n).le
  · exact cost_nonneg hK p

/-- Extending by a group of children multiplies the cost by `adj` and their prices. -/
theorem layer_local (hK : Choice E K) {j : W} (hj : j ∈ E.core) (n : ℕ) {r : Record E.F.N W}
    (hr : r ∈ E.layer j (n + 1)) :
    E.cost K r ≤ E.gA K n (r.cut n) * ∏ nd ∈ r.newNodes n, E.price K nd.1 nd.2 := by
  obtain ⟨X, hX, rfl⟩ := mem_image.mp hr
  rw [cut_cut _ (Nat.le_succ n)]
  by_cases hn : n < (E.pattern X j).length
  · have hb := E.kids_le_found X j n
    have hmono := kids_take_le (E.pattern X j) (by omega : n ≤ n + 1)
    obtain ⟨D, hfa⟩ : ∃ D, (E.found X j).take (1 + kids ((E.pattern X j).take (n + 1))) =
        (E.found X j).take (1 + kids ((E.pattern X j).take n)) ++ D := by
      refine ⟨((E.found X j).drop (1 + kids ((E.pattern X j).take n))).take
        (kids ((E.pattern X j).take (n + 1)) - kids ((E.pattern X j).take n)), ?_⟩
      rw [← List.take_add]
      congr 1
      omega
    have hnd : (D.map fun β => (β, E.label X β)).Nodup := by
      have h1 : ((E.found X j).take (1 + kids ((E.pattern X j).take (n + 1)))).Nodup :=
        (E.found_nodup X j).sublist (List.take_sublist _ _)
      rw [hfa, List.nodup_append] at h1
      exact h1.2.1.map (fun x y h => congrArg Prod.fst h)
    rw [E.newNodes_eq X j hn hfa, List.prod_toFinset _ hnd]
    unfold gA
    rw [if_pos (by rw [cut_steps]; omega)]
    have hr1 : (List.range n).map (E.evAdj K ((E.fullRecord X j).cut (n + 1))) =
        (List.range n).map (E.evAdj K (E.fullRecord X j)) :=
      List.map_congr_left fun k hk => E.evAdj_cut X j (by rw [List.mem_range] at hk; omega)
    have hr2 : (List.range n).map (E.evAdj K ((E.fullRecord X j).cut n)) =
        (List.range n).map (E.evAdj K (E.fullRecord X j)) :=
      List.map_congr_left fun k hk => E.evAdj_cut X j (by rw [List.mem_range] at hk; omega)
    have hr3 := E.evAdj_cut (K := K) X j (le_refl n)
    have hr4 := E.evAdj_cut (K := K) X j (by omega : n ≤ n + 1)
    unfold cost
    rw [cut_nodes, cut_nodes, cut_total, cut_total, cut_steps, cut_steps, hfa,
      min_eq_left hn.le, min_eq_left (by omega : n + 1 ≤ (E.pattern X j).length),
      List.range_succ]
    simp only [List.map_append, List.prod_append, List.map_cons, List.map_nil, List.prod_cons,
      List.prod_nil, mul_one]
    rw [hr1, hr2, hr3, hr4]
    apply le_of_eq
    ring
  · have he : (E.fullRecord X j).cut (n + 1) = (E.fullRecord X j).cut n := by
      refine rec_ext rfl rfl ?_ ?_
      · have e1 : (E.pattern X j).take (n + 1) = (E.pattern X j).take n := by
          rw [List.take_of_length_le (by omega), List.take_of_length_le (by omega)]
        rw [cut_nodes, cut_nodes, e1]
      · rw [cut_steps, cut_steps]
        omega
    rw [he]
    have hnew : ((E.fullRecord X j).cut n).newNodes n = ∅ := by
      unfold Record.newNodes
      rw [if_neg (by rw [cut_steps]; omega)]
    rw [hnew, prod_empty, mul_one]
    unfold gA
    split_ifs
    · rw [E.evAdj_cut X j le_rfl, E.evAdj_none X j (by omega), mul_one]
    · exact le_rfl

/-- The allowance of a stage pays for all its possible children. -/
theorem layer_allowance (hK : Choice E K) {j : W} (hj : j ∈ E.core) (n : ℕ)
    {p : Record E.F.N W} (hp : p ∈ E.layer j n) :
    E.gA K n p * Real.exp (∑ nd ∈ E.gOffered n p, E.price K nd.1 nd.2) ≤ E.cost K p := by
  have hc := cost_nonneg hK p
  obtain ⟨X, hX, rfl⟩ := mem_image.mp hp
  unfold gA gOffered
  split_ifs with hs
  swap
  · simp
  unfold offeredAt evAdj
  rw [hs]
  rcases hev : ((E.fullRecord X j).cut n).eventAt n with _ | ⟨σ, β, z⟩
  · simp
  · simp only
    have hmem := eventAt_mem hev
    rw [cut_nodes] at hmem
    obtain ⟨γ, hγ, hγe⟩ := List.mem_map.mp hmem
    rw [Prod.mk.injEq] at hγe
    obtain ⟨rfl, rfl⟩ := hγe
    have hβ : γ ∈ E.coreBlocks := E.found_core X hj γ (List.mem_of_mem_take hγ)
    have hz : rows (E.label X γ) ⊆ E.bset γ := by
      rw [rows_label]
      exact filter_subset _ _
    have := adj_offered hK hβ hz σ
    calc E.cost K ((E.fullRecord X j).cut n) * E.adj K γ (E.label X γ) σ *
          Real.exp (∑ nd ∈ E.offered γ (E.label X γ) σ, E.price K nd.1 nd.2)
        = E.cost K ((E.fullRecord X j).cut n) * (E.adj K γ (E.label X γ) σ *
          Real.exp (∑ nd ∈ E.offered γ (E.label X γ) σ, E.price K nd.1 nd.2)) := by ring
      _ ≤ E.cost K ((E.fullRecord X j).cut n) * 1 := mul_le_mul_of_nonneg_left this hc
      _ = _ := mul_one _

private theorem evAdj_finish (X : W → ℕ) (j : W) {k : ℕ} (hk : k < (E.pattern X j).length)
    (h : (E.pattern X j)[k] = Event.finish) : E.evAdj K (E.fullRecord X j) k = 1 := by
  simp [evAdj, Record.eventAt, fullRecord, List.getElem?_eq_getElem hk, h]

private theorem cut_zero (X : W → ℕ) (j : W) :
    (E.fullRecord X j).cut 0 =
      ⟨E.Wc X j, E.pattern X j, [(E.blk j, E.label X (E.blk j))], 0⟩ := by
  refine rec_ext rfl rfl ?_ ?_
  · rw [cut_nodes]
    simp [kids, E.found_eq X j]
  · rw [cut_steps]
    simp

variable (E) in
/-- The stages of the successful stages of `β`, in order. -/
private noncomputable def stagesOf (X : W → ℕ) (j : W) (β : Fin E.F.N ⊕ W) : List Stage :=
  ((E.log X j).filter fun r => r.parent = β).map (·.stage)

variable (E K) in
/-- The share of the allowance of a block reserved for one of its stages. -/
private noncomputable def allowPart (z : Finset W × Finset W) : Stage → ℝ
  | Stage.direct => Real.exp (∑ v ∈ rows z, E.Lc K v)
  | Stage.large => Real.exp 1
  | Stage.bin _ => 1

private theorem allow_eq (β : Fin E.F.N ⊕ W) (z : Finset W × Finset W) :
    E.allow K β z = ((E.stages β).map (E.allowPart K z)).prod := by
  cases β with
  | inl i => simp [allow, stages, allowPart, List.map_map, Function.comp_def]
  | inr s => simp [allow, stages, allowPart]

/-- The allowance of a block pays for its consumed direct and large-incidence stages,
leaving the triggers of its successful bins. -/
private theorem block_bound (hK : Choice E K) (β : Fin E.F.N ⊕ W) (z : Finset W × Finset W)
    {S : List Stage} (hS : S.Sublist (E.stages β)) :
    Real.exp (-((S.map (E.need β)).sum : ℝ)) ≤ E.allow K β z * (S.map (E.adj K β z)).prod := by
  rw [← prod_exp_neg, allow_eq]
  have hL : 0 ≤ ∑ v ∈ rows z, E.Lc K v := sum_nonneg fun v _ => (Lc_mem hK v).1
  refine sublist_prod hS (E.allowPart K z) (E.adj K β z)
    (fun σ => Real.exp (-(E.need β σ : ℝ))) ?_ ?_ ?_ ?_
  · intro σ
    cases σ with
    | direct => exact Real.one_le_exp hL
    | large => exact Real.one_le_exp (by norm_num)
    | bin ℓ => exact le_rfl
  · intro σ
    exact (adj_pos _ _ _).le
  · intro σ
    exact (Real.exp_pos _).le
  · intro σ
    cases σ with
    | direct =>
      show Real.exp (-((1 : ℕ) : ℝ)) ≤
        Real.exp (∑ v ∈ rows z, E.Lc K v) * Real.exp (-∑ v ∈ rows z, E.Lc K v)
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      exact Real.exp_le_one_iff.mpr (by norm_num)
    | large =>
      show Real.exp (-((1 : ℕ) : ℝ)) ≤ Real.exp 1 * Real.exp (-1)
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by norm_num)
    | bin ℓ =>
      show Real.exp (-(E.need β (Stage.bin ℓ) : ℝ)) ≤
        1 * Real.exp (-(E.need β (Stage.bin ℓ) : ℝ))
      rw [one_mul]

private theorem wtB_eq (hK : Choice E K) (β : Fin E.F.N ⊕ W) (z : Finset W × Finset W) :
    E.wtB K β z = (if β ∈ E.Jexc.image Sum.inr then (K.δ E.F.η)⁻¹ else 1) * E.wtD K β z := by
  have hδ := hK.δ_spec.1
  cases β with
  | inl i => simp [wtD]
  | inr s =>
    by_cases hs : s ∈ E.Jexc
    · have hm : (Sum.inr s : Fin E.F.N ⊕ W) ∈ E.Jexc.image Sum.inr := mem_image_of_mem _ hs
      simp only [wtD, hs, hm, if_true]
      rw [← mul_assoc, inv_mul_cancel₀ hδ.ne', one_mul]
    · have hm : (Sum.inr s : Fin E.F.N ⊕ W) ∉ E.Jexc.image Sum.inr := by
        simp [hs]
      simp only [wtD, hs, hm, if_false, one_mul]

private theorem wtD_nonneg (hK : Choice E K) (β : Fin E.F.N ⊕ W) (z : Finset W × Finset W) :
    0 ≤ E.wtD K β z := by
  have h := (price_nonneg hK β z).2
  have hδ := hK.δ_spec.1
  cases β with
  | inl i => exact h
  | inr s =>
    simp only [wtD]
    exact mul_nonneg (by split_ifs <;> linarith) h

private theorem κ_le (hK : Choice E K) (w : ℕ) :
    E.κ K w ≤ (K.δ E.F.η)⁻¹ ^ K.k0 * (1 / 128 : ℝ) ^ w := by
  unfold κ
  rw [mul_comm (-(K.u - 1)) (w : ℝ), Real.exp_nat_mul, mul_assoc, ← mul_pow]
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg (inv_nonneg.mpr hK.δ_spec.1.le) _)
  exact pow_le_pow_left₀ (by positivity) hK.tilt w

/-- The growth of the discovery records. -/
noncomputable def growth (hK : Choice E K) (j : W) (hj : j ∈ E.core) :
    Growth (Record E.F.N W) (Node E.F.N W) where
  layer := E.layer j
  parent n r := r.cut n
  cost _ r := E.cost K r
  choices n r := r.newNodes n
  offered := E.gOffered
  price _ _ nd := E.price K nd.1 nd.2
  A := E.gA K
  prev n _ hr := layer_prev j n hr
  uniq n p := layer_uniq hj n p
  avail n _ hr := layer_avail hj n hr
  priced _ _ nd _ := (price_nonneg hK nd.1 nd.2).1
  scale n p := gA_nonneg hK n p
  local_cost n _ hr := layer_local hK hj n hr
  allowance n _ hp := layer_allowance hK hj n hp

/-- Every marked colouring has its complete record in the final layer. -/
theorem full_mem (j : W) {X : W → ℕ} (hX : X ∈ E.marked j) :
    E.fullRecord X j ∈ E.layer j (E.nF j) := by
  refine mem_image.mpr ⟨X, hX, E.cut_full X j ?_⟩
  exact le_sup (f := fun X => (E.pattern X j).length) hX

/-- The product bound of the discovered blocks times `2^W` is at most the final cost
(uses `|J_exc| ≤ k₀`, `δ ≤ 1`, and `Σ_{successful bins} s_{iℓ} ≤ W`). -/
theorem final_cost (hK : Choice E K) {j : W} (hj : j ∈ E.core) {X : W → ℕ}
    (hX : X ∈ E.marked j) :
    E.Bnodes K (E.fullRecord X j) * 2 ^ (E.fullRecord X j).total ≤
      E.cost K (E.fullRecord X j) := by
  have hXu : E.IsUser X j := (mem_filter.mp hX).2
  have hF := E.found_nodup X j
  have hδ := hK.δ_spec
  -- the products over the nodes
  have h1 : E.Bnodes K (E.fullRecord X j) =
      ∏ β ∈ (E.found X j).toFinset, E.wtB K β (E.label X β) := by
    rw [List.prod_toFinset _ hF]
    simp only [Bnodes, fullRecord, List.map_map, Function.comp_def]
  have h2 : ((E.fullRecord X j).nodes.map fun nd => E.price K nd.1 nd.2).prod =
      ∏ β ∈ (E.found X j).toFinset, E.price K β (E.label X β) := by
    rw [List.prod_toFinset _ hF]
    simp only [fullRecord, List.map_map, Function.comp_def]
  -- the consumed events, grouped by parent
  have h3 : ((List.range (E.fullRecord X j).steps).map (E.evAdj K (E.fullRecord X j))).prod =
      ∏ β ∈ (E.found X j).toFinset, ((E.stagesOf X j β).map (E.adj K β (E.label X β))).prod := by
    have hsteps : (E.fullRecord X j).steps = (E.pattern X j).length := rfl
    have hg : ∀ k (hk : k < (E.pattern X j).length), E.evAdj K (E.fullRecord X j) k =
        if isAdd (E.pattern X j)[k] then
          (fun m => if h : m < (E.log X j).length then
            E.adj K (E.log X j)[m].parent (E.label X (E.log X j)[m].parent) (E.log X j)[m].stage
            else 1) (((E.pattern X j).take k).countP isAdd)
        else 1 := by
      intro k hk
      rcases E.event_log X j hk with h | ⟨hm, hev, -, -, -, hpar⟩
      · rw [E.evAdj_finish X j hk h, h]
        rfl
      · rw [hev]
        simp only [isAdd, if_true, dif_pos hm]
        unfold evAdj
        rw [E.eventAt_full_add X j hk hev hpar]
    rw [hsteps, prod_events _ (fun m => if h : m < (E.log X j).length then
        E.adj K (E.log X j)[m].parent (E.label X (E.log X j)[m].parent) (E.log X j)[m].stage
        else 1) _ hg, E.adds_count X j,
      range_dite (E.log X j) (fun r => E.adj K r.parent (E.label X r.parent) r.stage)]
    conv_lhs => rw [E.log_grouped X j]
    rw [list_prod_flatMap, ← List.prod_toFinset _ hF]
    refine prod_congr rfl fun β _ => ?_
    unfold stagesOf
    rw [List.map_map]
    congr 1
    apply List.map_congr_left
    intro r hr
    rw [List.mem_filter, decide_eq_true_eq] at hr
    simp only [Function.comp_apply, hr.2]
  -- the triggers
  have h4 : ∑ β ∈ (E.found X j).toFinset, ((E.stagesOf X j β).map (E.need β)).sum ≤
      E.Wc X j := by
    have hn := E.need_sum X hj
    have e : ((E.log X j).map fun r => E.need r.parent r.stage).sum =
        ∑ β ∈ (E.found X j).toFinset, ((E.stagesOf X j β).map (E.need β)).sum := by
      conv_lhs => rw [E.log_grouped X j]
      rw [list_sum_flatMap, ← List.sum_toFinset _ hF]
      refine sum_congr rfl fun β _ => ?_
      unfold stagesOf
      rw [List.map_map]
      congr 1
      apply List.map_congr_left
      intro r hr
      rw [List.mem_filter, decide_eq_true_eq] at hr
      simp only [Function.comp_apply, hr.2]
    omega
  have h4' : (∑ β ∈ (E.found X j).toFinset, (((E.stagesOf X j β).map (E.need β)).sum : ℝ)) ≤
      E.Wc X j := by
    exact_mod_cast h4
  -- the users
  have h5 : (∑ β ∈ (E.found X j).toFinset, ((rows (E.label X β)).card : ℝ)) = E.Wc X j := by
    rw [(E.m_le X hj hXu).2]
    push_cast
    refine sum_congr rfl fun β _ => ?_
    rw [rows_label]
  -- the exceptional singletons
  have h7 : ∏ β ∈ (E.found X j).toFinset, E.wtB K β (E.label X β) ≤
      (K.δ E.F.η)⁻¹ ^ K.k0 * ∏ β ∈ (E.found X j).toFinset, E.wtD K β (E.label X β) := by
    rw [prod_congr rfl fun β _ => wtB_eq hK β (E.label X β), prod_mul_distrib, prod_ite,
      prod_const, prod_const_one, mul_one]
    refine mul_le_mul_of_nonneg_right ?_ (prod_nonneg fun β _ => wtD_nonneg hK β _)
    refine pow_le_pow_right₀ ((one_le_inv₀ hδ.1).mpr hδ.2.1) ?_
    calc ((E.found X j).toFinset.filter fun β => β ∈ E.Jexc.image Sum.inr).card
        ≤ (E.Jexc.image Sum.inr).card := card_le_card fun β hβ => (mem_filter.mp hβ).2
      _ ≤ E.Jexc.card := card_image_le
      _ ≤ K.k0 := hK.J
  -- the allowances
  have hA : Real.exp (-(E.Wc X j : ℝ)) ≤
      (∏ β ∈ (E.found X j).toFinset, E.allow K β (E.label X β)) *
        ∏ β ∈ (E.found X j).toFinset, ((E.stagesOf X j β).map (E.adj K β (E.label X β))).prod := by
    rw [← prod_mul_distrib]
    calc Real.exp (-(E.Wc X j : ℝ))
        ≤ Real.exp (-∑ β ∈ (E.found X j).toFinset, (((E.stagesOf X j β).map (E.need β)).sum : ℝ)) :=
          Real.exp_le_exp.mpr (by linarith)
      _ = ∏ β ∈ (E.found X j).toFinset, Real.exp (-(((E.stagesOf X j β).map (E.need β)).sum : ℝ)) := by
          rw [← sum_neg_distrib, Real.exp_sum]
      _ ≤ _ := prod_le_prod₀ (fun β _ => (Real.exp_pos _).le)
          fun β _ => block_bound hK β _ (E.log_stages X j β)
  have hE : ∏ β ∈ (E.found X j).toFinset, Real.exp (K.u * (rows (E.label X β)).card) =
      Real.exp (K.u * E.Wc X j) := by
    rw [← Real.exp_sum, ← mul_sum, h5]
  have hprice : ∏ β ∈ (E.found X j).toFinset, E.price K β (E.label X β) =
      (∏ β ∈ (E.found X j).toFinset, E.wtD K β (E.label X β)) * Real.exp (K.u * E.Wc X j) *
        ∏ β ∈ (E.found X j).toFinset, E.allow K β (E.label X β) := by
    unfold price
    rw [prod_mul_distrib, prod_mul_distrib, hE]
  have hexp : Real.exp (-(K.u - 1) * E.Wc X j) * Real.exp (K.u * E.Wc X j) *
      Real.exp (-(E.Wc X j : ℝ)) = 1 := by
    have e0 : (-(K.u - 1) * E.Wc X j + K.u * E.Wc X j + -(E.Wc X j : ℝ)) = 0 := by ring
    rw [← Real.exp_add, ← Real.exp_add, e0, Real.exp_zero]
  have hδk : 0 ≤ (K.δ E.F.η)⁻¹ ^ K.k0 := pow_nonneg (inv_nonneg.mpr hδ.1.le) _
  have hD : 0 ≤ ∏ β ∈ (E.found X j).toFinset, E.wtD K β (E.label X β) :=
    prod_nonneg fun β _ => wtD_nonneg hK β _
  unfold cost
  rw [h1, h2, h3, hprice]
  have htot : (E.fullRecord X j).total = E.Wc X j := rfl
  rw [htot]
  unfold κ
  set PD := ∏ β ∈ (E.found X j).toFinset, E.wtD K β (E.label X β)
  set PA := ∏ β ∈ (E.found X j).toFinset, E.allow K β (E.label X β)
  set PJ := ∏ β ∈ (E.found X j).toFinset, ((E.stagesOf X j β).map (E.adj K β (E.label X β))).prod
  set PB := ∏ β ∈ (E.found X j).toFinset, E.wtB K β (E.label X β)
  set w := E.Wc X j
  have h2w : (0 : ℝ) ≤ 2 ^ w := by positivity
  have hnn : 0 ≤ (K.δ E.F.η)⁻¹ ^ K.k0 * 2 ^ w * PD *
      (Real.exp (-(K.u - 1) * w) * Real.exp (K.u * w)) := by positivity
  calc PB * 2 ^ w ≤ ((K.δ E.F.η)⁻¹ ^ K.k0 * PD) * 2 ^ w := mul_le_mul_of_nonneg_right h7 h2w
    _ = ((K.δ E.F.η)⁻¹ ^ K.k0 * 2 ^ w * PD *
          (Real.exp (-(K.u - 1) * w) * Real.exp (K.u * w))) * Real.exp (-(w : ℝ)) := by
        calc ((K.δ E.F.η)⁻¹ ^ K.k0 * PD) * 2 ^ w = (K.δ E.F.η)⁻¹ ^ K.k0 * 2 ^ w * PD *
              (Real.exp (-(K.u - 1) * w) * Real.exp (K.u * w) * Real.exp (-(w : ℝ))) := by
              rw [hexp]
              ring
          _ = _ := by ring
    _ ≤ ((K.δ E.F.η)⁻¹ ^ K.k0 * 2 ^ w * PD *
          (Real.exp (-(K.u - 1) * w) * Real.exp (K.u * w))) * (PA * PJ) :=
        mul_le_mul_of_nonneg_left hA hnn
    _ = _ := by ring

/-- The roots: summing over `W`, the patterns and the root supports. -/
theorem layer0_sum (hK : Choice E K) {j : W} (hj : j ∈ E.core) :
    ∑ r ∈ E.layer j 0, E.cost K r ≤ 2 * ((K.δ E.F.η)⁻¹ ^ K.k0 * K.Root E.F.η) := by
  have hRoot : 0 ≤ K.Root E.F.η := le_trans (by linarith [hK.R_ge_one]) (le_max_right _ _)
  have hδk : 0 ≤ (K.δ E.F.η)⁻¹ ^ K.k0 := pow_nonneg (inv_nonneg.mpr hK.δ_spec.1.le) _
  have hmaps : ∀ r ∈ E.layer j 0, (r.total, r.pattern) ∈
      (E.marked j).image fun X => (E.Wc X j, E.pattern X j) := by
    intro r hr
    obtain ⟨X, hX, rfl⟩ := mem_image.mp hr
    exact mem_image.mpr ⟨X, hX, rfl⟩
  rw [← sum_fiberwise_of_maps_to hmaps]
  refine pattern_sum _ Prod.fst (fun k p => Event.code k p.2) ?_ _ _ (mul_nonneg hδk hRoot) ?_
  · intro k p hp p' hp' he
    rw [coe_filter, Set.mem_ofPred_eq] at hp hp'
    obtain ⟨hp, hpk⟩ := hp
    obtain ⟨hp', hpk'⟩ := hp'
    obtain ⟨X, hX, rfl⟩ := mem_image.mp hp
    obtain ⟨X', hX', rfl⟩ := mem_image.mp hp'
    have hP := E.pattern_code X X' hj (mem_filter.mp hX).2 (mem_filter.mp hX').2 hpk hpk' he
    exact Prod.ext (hpk.trans hpk'.symm) hP
  · intro p hp
    obtain ⟨X, hX, rfl⟩ := mem_image.mp hp
    dsimp only
    have hsub : (E.layer j 0).filter
          (fun r => (r.total, r.pattern) = (E.Wc X j, E.pattern X j)) ⊆
        (univ : Finset (Finset W × Finset W)).image
          fun z => (⟨E.Wc X j, E.pattern X j, [(E.blk j, z)], 0⟩ : Record E.F.N W) := by
      intro r hr
      obtain ⟨hr, hre⟩ := mem_filter.mp hr
      obtain ⟨X', -, rfl⟩ := mem_image.mp hr
      rw [cut_zero] at hre ⊢
      simp only [Prod.mk.injEq] at hre
      obtain ⟨h1, h2⟩ := hre
      rw [h1, h2]
      exact mem_image.mpr ⟨_, mem_univ _, rfl⟩
    have hinj : Set.InjOn
        (fun z => (⟨E.Wc X j, E.pattern X j, [(E.blk j, z)], 0⟩ : Record E.F.N W))
        ↑(univ : Finset (Finset W × Finset W)) := by
      intro z _ z' _ h
      simpa using h
    calc ∑ r ∈ (E.layer j 0).filter
            (fun r => (r.total, r.pattern) = (E.Wc X j, E.pattern X j)), E.cost K r
        ≤ ∑ r ∈ (univ : Finset (Finset W × Finset W)).image
            (fun z => (⟨E.Wc X j, E.pattern X j, [(E.blk j, z)], 0⟩ : Record E.F.N W)),
            E.cost K r :=
          sum_le_sum_of_subset_of_nonneg hsub fun r _ _ => cost_nonneg hK r
      _ = ∑ z : Finset W × Finset W, E.κ K (E.Wc X j) * E.price K (E.blk j) z := by
          rw [sum_image hinj]
          refine sum_congr rfl fun z _ => ?_
          simp [cost]
      _ = E.κ K (E.Wc X j) * ∑ z : Finset W × Finset W, E.price K (E.blk j) z :=
          (mul_sum _ _ _).symm
      _ ≤ (K.δ E.F.η)⁻¹ ^ K.k0 * (1 / 128 : ℝ) ^ E.Wc X j * K.Root E.F.η :=
          mul_le_mul (κ_le hK _) (root_block hK (E.blk_mem hj).1)
            (sum_nonneg fun z _ => (price_nonneg hK _ z).1) (mul_nonneg hδk (by positivity))
      _ = _ := by ring

theorem Bnodes_nonneg (hK : Choice E K) (r : Record E.F.N W) : 0 ≤ E.Bnodes K r := by
  unfold Bnodes
  exact List.prod_nonneg fun x hx => by
    obtain ⟨nd, -, rfl⟩ := List.mem_map.mp hx
    exact (price_nonneg hK nd.1 nd.2).2

end Explorer

end Endpoint.External.Discovery
