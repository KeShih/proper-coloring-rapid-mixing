import Endpoint.Isolate
import Mathlib.Combinatorics.SimpleGraph.DeleteEdges

/-! # Descent of the slow current at a full-list leaf

Erase the zero-mass leaf from every marked component. Projecting onto
the modes marking a given nonempty remaining tree combines the two
possible lifts of that tree. Only one lift is active at any coloring.
-/

open Finset ColoringFiveQuarters Endpoint.Pinning Endpoint.Forest Endpoint.Pinning.Cube
open Endpoint.Palette.Isolated Endpoint.Palette.Separate
open scoped Classical

namespace Endpoint.Palette.Leaf

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj] {L : V → Finset ℕ}
  {s : Finset V} {σ : V → ℕ} {T : Finset ℕ} {e : V → Option ℕ} {v : V}
  {d : Finset V} {a b : ℕ}

private theorem tree_compl (h : G.degree v = 1) :
    G.IsTree ↔ (G.induce {v}ᶜ).IsTree := by
  have hc : G.Connected ↔ (G.induce {v}ᶜ).Connected := by
    refine ⟨fun hg => hg.induce_compl_singleton_of_degree_eq_one h, fun hg => ?_⟩
    obtain ⟨u, hu, _⟩ := SimpleGraph.degree_eq_one_iff_existsUnique_adj.mp h
    have hu' : u ∈ ({v} : Set V)ᶜ := hu.ne.symm
    refine (SimpleGraph.connected_iff_exists_forall_reachable _).mpr ⟨u, fun y => ?_⟩
    by_cases hy : y = v
    · exact hy.symm ▸ hu.symm.reachable
    · exact SimpleGraph.Reachable.map (SimpleGraph.Embedding.induce {v}ᶜ).toHom
        (hg.preconnected ⟨u,hu'⟩ ⟨y,hy⟩)
  rw [SimpleGraph.isTree_iff_connected_and_card, SimpleGraph.isTree_iff_connected_and_card,
    hc, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    SimpleGraph.card_edgeSet, SimpleGraph.card_edgeSet, Fintype.card_compl_set,
    SimpleGraph.card_edgeFinset_induce_compl_singleton,
    SimpleGraph.card_edgeFinset_deleteIncidenceSet, h]
  have he := G.degree_le_card_edgeFinset v
  have hv : Fintype.card (↥({v} : Set V)) = 1 := Fintype.card_unique
  have hp : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨v⟩
  exact and_congr_right fun _ => by omega

omit [Fintype V] in
theorem tree_erase (hv : v ∈ d) (hu : ∃! u : ↥d, G.Adj v u.val) :
    (G.induce (↑d : Set V)).IsTree ↔ (G.induce (↑(d.erase v) : Set V)).IsTree := by
  let z : ↥(↑d : Set V) := ⟨v,hv⟩
  let H := G.induce (↑d : Set V)
  have hz : H.degree z = 1 := SimpleGraph.degree_eq_one_iff_existsUnique_adj.mpr hu
  let φ : H.induce {z}ᶜ ≃g G.induce (↑(d.erase v) : Set V) :=
    { toFun := fun i => ⟨i.val.val, mem_erase.mpr ⟨fun h => i.property (Subtype.ext h),
        i.val.property⟩⟩
      invFun := fun i => ⟨⟨i.val, (mem_erase.mp i.property).2⟩,
        fun h => (mem_erase.mp i.property).1 (congrArg Subtype.val h)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_rel_iff' := by intro i j; rfl }
  exact (tree_compl hz).trans φ.isTree_iff

local notation "W" => B G L s σ
local notation "M" => Walsh.Mode W
local notation "S" => {x // x ∈ pinned G L s σ}
local notation "P" => {x // x ∈ sector G L s σ T e}

def Thin (G : SimpleGraph V) [DecidableRel G.Adj] (s : Finset V)
    (e : V → Option ℕ) (v : V) : Prop :=
  ((s.filter (G.Adj v)).filter fun i => e i = none).card ≤ 1

variable {x y : ↥(pinned G L s σ)}

def Reduced (G : SimpleGraph V) (L : V → Finset ℕ) (s : Finset V)
    (v : V) (x : V → ℕ) (a b : ℕ) (d : Finset V) : Prop :=
  d ⊆ s ∧ (G.induce (↑d : Set V)).IsTree ∧
  (∀ i ∈ d, (x i = a ∨ x i = b) ∧ a ∈ L i ∧ b ∈ L i) ∧
  ∀ i ∈ d, ∀ j, j ≠ v → G.Adj i j → (x j = a ∨ x j = b) → j ∈ d

omit [Fintype V] [DecidableEq V] in
theorem neighbor_unique (ha : Thin G s e v) {i j : V} (hi : i ∈ s) (hj : j ∈ s)
    (ei : e i = none) (ej : e j = none) (hvi : G.Adj v i) (hvj : G.Adj v j) : i = j :=
  card_le_one.mp ha _ (mem_filter.mpr ⟨mem_filter.mpr ⟨hi,hvi⟩,ei⟩)
    _ (mem_filter.mpr ⟨mem_filter.mpr ⟨hj,hvj⟩,ej⟩)

omit [Fintype V] in
theorem has_neighbor (hn : v ∉ d) (hd : d.Nonempty)
    (ht : (G.induce (↑(insert v d) : Set V)).IsTree) : ∃ i ∈ d, G.Adj v i := by
  obtain ⟨i,hi⟩ := hd
  let D := (↑(insert v d) : Set V)
  let z : D := ⟨v, mem_insert_self _ _⟩
  have r : Relation.ReflTransGen (G.induce D).Adj z ⟨i,mem_insert_of_mem hi⟩ :=
    (SimpleGraph.reachable_iff_reflTransGen ..).mp (ht.connected.preconnected _ _)
  by_contra! hf
  suffices h : ∀ j : D, Relation.ReflTransGen (G.induce D).Adj z j →
      j.val = v from hn ((show i = v from h _ r) ▸ hi)
  intro j h
  induction h with
  | refl => rfl
  | @tail a b _ hab ih =>
    have h : G.Adj a.val b.val := hab
    rw [ih] at h
    exact (hf _ ((mem_insert.mp b.property).resolve_left h.ne.symm) h).elim

theorem reduce_insert (hx : extKey s T x.val = e)
    (hp : ({a,b} : Finset ℕ) ⊆ T) (ha : Thin G s e v)
    (hn : v ∉ d) (hd : d.Nonempty) (h : Active G L s x.val a b (insert v d)) :
    Reduced G L s v x.val a b d := by
  obtain ⟨i,hi,hvi⟩ := has_neighbor (G := G) hn hd h.2.1
  have hu : ∃! j : ↥(insert v d), G.Adj v j.val := by
    refine ⟨⟨i,mem_insert_of_mem hi⟩,hvi,fun j hj => Subtype.ext ?_⟩
    exact neighbor_unique ha (h.1 j.property) (h.1 (mem_insert_of_mem hi))
      (free_of_active (x := x) hx hp h _ j.property)
      (free_of_active (x := x) hx hp h _ (mem_insert_of_mem hi)) hj hvi
  have ht := (tree_erase (G := G) (mem_insert_self v d) hu).mp h.2.1
  rw [erase_insert hn] at ht
  exact ⟨fun j hj => h.1 (mem_insert_of_mem hj), ht, fun j hj => h.2.2.1 _ (mem_insert_of_mem hj),
    fun i hi j hj hij h' => (mem_insert.mp (h.2.2.2 _ (mem_insert_of_mem hi) _ hij h')).resolve_left hj⟩

theorem lift (hx : extKey s T x.val = e) (hv : e v = none)
    (hl : T ⊆ residual G L s σ v) (hp : ({a,b} : Finset ℕ) ⊆ T)
    (ha : Thin G s e v) (hn : v ∉ d) (hr : Reduced G L s v x.val a b d) :
    Active G L s x.val a b d ∨ Active G L s x.val a b (insert v d) := by
  by_cases hh : ∃ i ∈ d, G.Adj i v ∧ (x.val v = a ∨ x.val v = b)
  case neg =>
    left
    refine ⟨hr.1,hr.2.1,hr.2.2.1,fun i hi j hij hj => ?_⟩
    exact hr.2.2.2 i hi j (by rintro rfl; exact hh ⟨i,hi,hij,hj⟩) hij hj
  right
  obtain ⟨i,hi,hiv,hxv⟩ := hh
  have hvs := (live_of_key hv (⟨x,mem_sector.mpr hx⟩ : P)).1
  have hi' (j) (hj : j ∈ d) : e j = none := by
    have hT : x.val j ∈ T := hp (by simpa using (hr.2.2.1 j hj).1)
    rw [← congrFun hx j]
    simp [extKey, hr.1 hj, hT]
  have hu : ∃! j : ↥(insert v d), G.Adj v j.val := by
    refine ⟨⟨i,mem_insert_of_mem hi⟩,hiv.symm,fun j hj => Subtype.ext ?_⟩
    have hjd := (mem_insert.mp j.property).resolve_left hj.ne.symm
    exact neighbor_unique ha (hr.1 hjd) (hr.1 hi) (hi' _ hjd) (hi' _ hi) hj hiv.symm
  refine ⟨insert_subset hvs hr.1, (tree_erase (G := G) (mem_insert_self v d) hu).mpr
    (by rw [erase_insert hn]; exact hr.2.1), ?_, ?_⟩
  · intro j hj
    rcases mem_insert.mp hj with rfl|hj
    · exact ⟨hxv, (mem_sdiff.mp (hl (hp (by simp)))).1, (mem_sdiff.mp (hl (hp (by simp)))).1⟩
    exact hr.2.2.1 j hj
  · intro j hj k hjk hk
    by_cases hkv : k = v
    · simp [hkv]
    rcases mem_insert.mp hj with rfl|hj
    · have hT : x.val k ∈ T := hp (by simpa using hk)
      have hks : k ∈ s := by
        by_contra hns
        have hb := (mem_sdiff.mp (hl hT)).2
        exact hb (mem_image.mpr ⟨k,mem_sdiff.mpr
          ⟨by simpa using hjk,hns⟩,((mem_filter.mp x.property).2 k hns).symm⟩)
      have hk' : e k = none := by rw [← congrFun hx k]; simp [extKey, hks, hT]
      rw [neighbor_unique ha hks (hr.1 hi) hk' (hi' _ hi) hjk hiv.symm]
      exact mem_insert_of_mem hi
    exact mem_insert_of_mem (hr.2.2.2 j hj k hkv hjk hk)

theorem exclusive {z : V → ℕ} (hn : v ∉ d) (hd : d.Nonempty)
    (h : Active G L s z a b d) : ¬ Active G L s z a b (insert v d) := by
  intro h'
  obtain ⟨i,hi⟩ := hd
  exact hn (h'.sub h (mem_insert_of_mem hi) hi (mem_insert_self _ _))

theorem reduced_iff (hx : extKey s T x.val = e) (hv : e v = none)
    (hl : T ⊆ residual G L s σ v) (hp : ({a,b} : Finset ℕ) ⊆ T)
    (ha : Thin G s e v) (hn : v ∉ d) (hd : d.Nonempty) :
    Reduced G L s v x.val a b d ↔
      Active G L s x.val a b d ∨ Active G L s x.val a b (insert v d) := by
  refine ⟨lift (x := x) hx hv hl hp ha hn, ?_⟩
  rintro (h|h)
  · exact ⟨h.1,h.2.1,h.2.2.1,fun i hi j _ => h.2.2.2 i hi j⟩
  · exact reduce_insert (x := x) hx hp ha hn hd h

theorem reduced_eq (hr : related s T e v x y) (hn : v ∉ d) :
    Reduced G L s v x.val a b d ↔ Reduced G L s v y.val a b d := by
  unfold Reduced
  have h (i) (hi : i ∈ d) : x.val i = y.val i :=
    hr.2.2 i (by rintro rfl; contradiction)
  simp only [and_congr_right_iff]
  intro _ _
  apply and_congr
  · exact forall_congr' fun i => forall_congr' fun hi => by rw [h i hi]
  · exact forall_congr' fun i => forall_congr' fun hi => forall_congr' fun j =>
      forall_congr' fun hj => by rw [hr.2.2 j hj]

theorem evaluate (hx : extKey s T x.val = e) (hv : e v = none)
    (hl : T ⊆ residual G L s σ v) (hp : ({a,b} : Finset ℕ) ⊆ T)
    (ha : Thin G s e v) (hn : v ∉ d) (hd : d.Nonempty)
    (hab : Valid L a b) (f : S → ℝ) (h : Reduced G L s v x.val a b d) :
    ∃ z : S, extKey s T z.val = e ∧
      (∀ i, i ≠ v → z.val i = if i ∈ d then Equiv.swap a b (x.val i) else x.val i) ∧
      one {a,b} d f x + one {a,b} (insert v d) f x = (f x - f z) / 2 := by
  rcases (reduced_iff (x := x) hx hv hl hp ha hn hd).mp h with h|h
  · obtain ⟨z,hz,he,hf⟩ := present hab hp f x h
    exact ⟨z,hz.trans hx,fun i _ => he i,by rw [hf, absent hab f x (exclusive hn hd h), add_zero]⟩
  · obtain ⟨z,hz,he,hf⟩ := present hab hp f x h
    refine ⟨z,hz.trans hx,fun i hi => by simpa [hi] using he i, ?_⟩
    rw [hf, absent hab f x (fun h' => exclusive hn hd h' h), zero_add]

theorem combined (hv : e v = none)
    (hl : T ⊆ residual G L s σ v) (hp : ({a,b} : Finset ℕ) ⊆ T)
    (ha : Thin G s e v) (hn : v ∉ d) (hd : d.Nonempty)
    (hab : Valid L a b) (f : S → ℝ) (hf : ∀ x y, related s T e v x y → f x = f y)
    (hr : related s T e v x y) :
    one {a,b} d f x + one {a,b} (insert v d) f x =
      one {a,b} d f y + one {a,b} (insert v d) f y := by
  by_cases h : Reduced G L s v x.val a b d
  · obtain ⟨z,hz,ez,ex⟩ := evaluate (x := x) hr.1 hv hl hp ha hn hd hab f h
    obtain ⟨z',hz',ez',ey⟩ := evaluate (x := y) hr.2.1 hv hl hp ha hn hd hab f
      ((reduced_eq hr hn).mp h)
    have he : related s T e v z z' := by
      refine ⟨hz,hz',fun i hi => ?_⟩
      rw [ez i hi,ez' i hi,hr.2.2 i hi]
    rw [ex, ey, hf x y hr, hf z z' he]
  · have h' := mt (reduced_eq (a := a) (b := b) hr hn).mpr h
    obtain ⟨hx,hx'⟩ := not_or.mp (mt (reduced_iff (x := x) hr.1 hv hl hp ha hn hd).mpr h)
    obtain ⟨hy,hy'⟩ := not_or.mp (mt (reduced_iff (x := y) hr.2.1 hv hl hp ha hn hd).mpr h')
    rw [absent hab f x hx, absent hab f x hx', absent hab f y hy, absent hab f y hy']

def marks (v : V) (k : M) := (Walsh.trees W k).image fun D => D.erase v

theorem mark_iff (hn : v ∉ d) (k : M) :
    d ∈ marks v k ↔ d ∈ Walsh.trees W k ∨ insert v d ∈ Walsh.trees W k := by
  rw [marks,mem_image]
  constructor
  · rintro ⟨D,hD,rfl⟩
    by_cases hv : v ∈ D
    · exact Or.inr (by rw [insert_erase hv]; exact hD)
    · exact Or.inl (by rw [erase_eq_of_notMem hv]; exact hD)
  · rintro (h|h)
    · exact ⟨d,h,erase_eq_of_notMem hn⟩
    · exact ⟨_,h,erase_insert hn⟩

theorem proj_sum (hn : v ∉ d) (hd : d.Nonempty) (p : Finset ℕ) (f : S → ℝ) (x : S) :
    proj (Walsh.rows W) ((pairRows G L s σ p).filter fun k => d ∈ marks v k) f x =
      one p d f x + one p (insert v d) f x := by
  unfold one proj
  rw [sum_filter, sum_filter, sum_filter, ← sum_add_distrib]
  refine sum_congr rfl fun k hk => ?_
  simp only [mark_iff hn]
  have hn' (h : d ∈ Walsh.trees W k) : insert v d ∉ Walsh.trees W k :=
    fun h' => exclusive hn hd (active_mark h) (active_mark h')
  by_cases h : d ∈ Walsh.trees W k
  · simp [h, hn' h]
  · simp [h]

theorem preserves (hv : e v = none) (hl : T ⊆ residual G L s σ v)
    (ha : Thin G s e v) {p : Finset ℕ} (hp : p ⊆ T) (d : Finset V) :
    Preserves (Walsh.rows W) (related s T e v)
      ((pairRows G L s σ p).filter fun k => d ∈ marks v k) := by
  by_cases hm : ∃ k : M, pair k = p
  · obtain ⟨k,rfl⟩ := hm
    have hab := is_home (G := G) (L := L) (s := s) (σ := σ) k.1
    intro f hf x y hr
    by_cases hn : v ∈ d
    · have he (k : M) : d ∉ marks v k := by
        intro h
        obtain ⟨D,_,rfl⟩ := mem_image.mp h
        exact notMem_erase _ _ hn
      simp [proj, he]
    rcases d.eq_empty_or_nonempty with rfl | hd
    · have he (k : M) : ∅ ∈ marks v k ↔ {v} ∈ Walsh.trees W k := by
        rw [mark_iff (notMem_empty _)]
        have h : ∅ ∉ Walsh.trees W k := fun h => (active_mark h).ne.ne_empty rfl
        simp [h]
      have he' : ((pairRows G L s σ (pair k)).filter fun l => ∅ ∈ marks v l) =
          ((pairRows G L s σ (pair k)).filter fun l => {v} ∈ Walsh.trees W l) :=
        filter_congr fun l _ => he l
      rw [he']
      exact (single_zero hab hp f hf x hr.1).trans (single_zero hab hp f hf y hr.2.1).symm
    · rw [proj_sum hn hd, proj_sum hn hd]
      exact combined hv hl hp ha hn hd hab f hf hr
  · push Not at hm
    intro f _ x y _
    simp [proj,pairRows,hm]

theorem weight_eq (w : V → ℝ) (hw : w v = 0) (k : M) :
    let F := marks v k
    (if h : F.Nonempty then F.inf' h (fun D => ∑ i ∈ D, w i) else 0) = mass G L s σ w k := by
  intro F
  have hn : F.Nonempty := (Walsh.trees_nonempty W k).image _
  have hw' (D : Finset V) : (∑ i ∈ D.erase v, w i) = ∑ i ∈ D, w i := by
    by_cases h : v ∈ D
    · simp [sum_erase_eq_sub h,hw]
    · rw [erase_eq_of_notMem h]
  rw [dif_pos hn]
  unfold mass
  apply le_antisymm
  · refine le_inf' _ _ fun D hD => ?_
    rw [← hw' D]
    exact inf'_le _ (mem_image_of_mem _ hD)
  · refine le_inf' _ _ fun D hD => ?_
    obtain ⟨D,hD₀,rfl⟩ := mem_image.mp hD
    rw [hw']
    exact inf'_le (fun D : Finset V => ∑ i ∈ D, w i) hD₀

theorem pair_constant (hv : e v = none) (hl : T ⊆ residual G L s σ v)
    (ha : Thin G s e v) {p : Finset ℕ} (hp : p ⊆ T)
    (w : V → ℝ) (hw : w v = 0) (f : S → ℝ) (hf : ∀ x y, related s T e v x y → f x = f y)
    (x y : S) (hr : related s T e v x y) :
    action G L s σ (mass G L s σ w) f p x = action G L s σ (mass G L s σ w) f p y := by
  let w' := fun A : Finset (Finset V) => if h : A.Nonempty then
    A.inf' h (fun d => ∑ i ∈ d, w i) else 0
  have he (k : M) : w' (marks v k) = mass G L s σ w k := weight_eq w hw k
  have ho : ∀ i ∈ pairRows G L s σ p, ∀ j ∈ pairRows G L s σ p,
      ∑ z, Walsh.rows W i z * Walsh.rows W j z = if i = j then (1 : ℝ) else 0 :=
    fun i hi j hj => orthogonal ((mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm)
  have h := weighted ho (marks v) (fun k => (Walsh.trees_nonempty W k).image _)
    (preserves hv hl ha hp) w' f hf x y hr
  simp_rw [he] at h
  exact h

/-- At a full-list leaf the boundary generator on pullbacks is constant on
every extension fiber. Only the leaf mass must vanish. -/
theorem constant (hv : e v = none) (hl : T ⊆ residual G L s σ v)
    (ha : Thin G s e v) (w : V → ℝ) (hw : w v = 0)
    (d : ↥(modes G L s σ T e) → Finset V)
    (hd : Wins (fun k => Walsh.trees W k.val) (fun D => ∑ i ∈ D, w i) d)
    (u : ↥(deleted G L s σ T e v) → ℝ)
    {x y : P} (h : project G L s σ T e v x = project G L s σ T e v y) :
    let g := total (psi G L s σ T e) (slow (psi G L s σ T e)
      (fun k => ∑ i ∈ d k, w i) (u ∘ project G L s σ T e v))
    g x = g y := by
  let f := fun z : S => if hz : z ∈ sector G L s σ T e then
    u (project G L s σ T e v ⟨z,hz⟩) else 0
  have he : u ∘ project G L s σ T e v = fun z => f z.val := by
    funext z
    simp [f,z.property]
  have hf (z z' : S) (h : related s T e v z z') : f z = f z' := by
    simp only [f, dif_pos (mem_sector.mpr h.1), dif_pos (mem_sector.mpr h.2.1)]
    exact congrArg u (project_eq.mpr h.2.2)
  dsimp only
  rw [he, Isolated.split_total w d hd, Isolated.split_total w d hd]
  exact sum_congr rfl fun p hp => pair_constant hv hl ha (mem_powersetCard.mp hp).1 w hw f hf
    x.val y.val ⟨mem_sector.mp x.property,mem_sector.mp y.property,project_eq.mp h⟩

end

end Endpoint.Palette.Leaf
