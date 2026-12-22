import Endpoint.Diagonal
import Endpoint.Forest
import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-! # Active tree inversions on pinned coloring spaces

Ordered pairs of legal colorings encode directed inversions. Properness
at both ends forces the changed tree to be a whole two-color component.
-/

open Finset ColoringFiveQuarters

namespace Endpoint.Pinning

variable {V C : Type*} [DecidableEq C]

/-- The vertices changed by an inversion within the live set. -/
def changed (s : Finset V) (x y : V → C) : Finset V := s.filter fun i => x i ≠ y i

/-- The change is supported on an induced tree and interchanges the same
pair of colors at each vertex. Both endpoints will be required to be legal. -/
def TreeFlip (G : SimpleGraph V) (s : Finset V) (x y : V → C) : Prop :=
  (G.induce (↑(changed s x y) : Set V)).IsTree ∧
    ∀ i ∈ changed s x y, ∀ j ∈ changed s x y,
      (x j = x i ∧ y j = y i) ∨ (x j = y i ∧ y j = x i)

variable {G : SimpleGraph V} {L : V → Finset C} {s : Finset V} {x y z : V → C}

theorem TreeFlip.symm (h : TreeFlip G s x y) : TreeFlip G s y x := by
  have he : changed s y x = changed s x y := by ext; simp [changed, ne_comm]
  unfold TreeFlip
  rw [he]
  refine ⟨h.1, fun i hi j hj => ?_⟩
  exact (h.2 i hi j hj).imp And.symm And.symm

private theorem agree_on_tree (hx : IsProper G L x) (hz : IsProper G L z)
    (hy : TreeFlip G s x y) (hz' : TreeFlip G s x z)
    {i : V} (hi : i ∈ changed s x y) (he : y i = z i) :
    ∀ j ∈ changed s x y, y j = z j := by
  intro j hj
  let D := (↑(changed s x y) : Set V)
  have r : Relation.ReflTransGen (G.induce D).Adj (⟨i, hi⟩ : D) (⟨j, hj⟩ : D) :=
    (SimpleGraph.reachable_iff_reflTransGen ..).mp (hy.1.connected.preconnected _ _)
  suffices h : ∀ k : D, Relation.ReflTransGen (G.induce D).Adj (⟨i, hi⟩ : D) k →
      y k = z k from h _ r
  intro k hk
  induction hk with
  | refl => exact he
  | @tail a b _ hab ih =>
    have hab' : G.Adj (a : V) b := hab
    have hne := hx.2 _ _ hab'
    obtain ⟨e, e'⟩ := (hy.2 a a.property b b.property).resolve_left (fun h => hne h.1.symm)
    have ha : (a : V) ∈ changed s x z := by
      obtain ⟨ha, hne'⟩ := mem_filter.mp a.property
      exact mem_filter.mpr ⟨ha, ih ▸ hne'⟩
    have hb : (b : V) ∈ changed s x z := by
      refine mem_filter.mpr ⟨(mem_filter.mp b.property).1, ?_⟩
      rw [e, ih]
      exact hz.2 _ _ hab'
    exact e'.trans ((hz'.2 a ha b hb).resolve_left (fun h => hne h.1.symm)).2.symm

variable [Fintype V] [DecidableEq V] [DecidableRel G.Adj] {σ : V → C}

/-- A changed site and its new color determine the whole inversion. -/
theorem treeFlip_unique (hx : x ∈ pinned G L s σ) (hy : y ∈ pinned G L s σ)
    (hz : z ∈ pinned G L s σ) (hxy : TreeFlip G s x y) (hxz : TreeFlip G s x z)
    {i : V} (hi : i ∈ s) (hne : x i ≠ y i) (he : y i = z i) : y = z := by
  have hp {v} (hv : v ∈ pinned G L s σ) := (mem_Ω_iff G L v).mp (mem_filter.mp hv).1
  funext j
  by_cases hj : j ∈ s
  · by_cases h : x j = y j
    · by_cases h' : x j = z j
      · exact h.symm.trans h'
      · exact (agree_on_tree (hp hx) (hp hy) hxz hxy (mem_filter.mpr ⟨hi, he ▸ hne⟩)
          he.symm j (mem_filter.mpr ⟨hj, h'⟩)).symm
    · exact agree_on_tree (hp hx) (hp hz) hxy hxz (mem_filter.mpr ⟨hi, hne⟩)
        he j (mem_filter.mpr ⟨hj, h⟩)
  · exact ((mem_filter.mp hy).2 j hj).trans ((mem_filter.mp hz).2 j hj).symm

/-- Both orientations of each active tree inversion occur once. -/
noncomputable def inversions (G : SimpleGraph V) [DecidableRel G.Adj] (L : V → Finset C)
    (s : Finset V) (σ : V → C) : Finset ((V → C) × (V → C)) := by
  classical
  exact ((pinned G L s σ) ×ˢ (pinned G L s σ)).filter fun e => TreeFlip G s e.1 e.2

theorem mem_inversions {e : (V → C) × (V → C)} :
    e ∈ inversions G L s σ ↔
    (e.1 ∈ pinned G L s σ ∧ e.2 ∈ pinned G L s σ) ∧ TreeFlip G s e.1 e.2 := by
  classical
  exact mem_filter.trans (and_congr_left' mem_product)

theorem swap_inversion {e : (V → C) × (V → C)} (h : e ∈ inversions G L s σ) :
    e.swap ∈ inversions G L s σ := by
  rw [mem_inversions] at *
  exact ⟨h.1.symm, h.2.symm⟩

/-- The directed hits of one site inject into each endpoint color class. -/
theorem hit_bound (G : SimpleGraph V) [DecidableRel G.Adj] (L : V → Finset C)
    (σ : V → C) {i : V} (hi : i ∈ s) {a b : C} (hne : a ≠ b) :
    let T := pinned G L s σ
    let H := (inversions G L s σ).filter fun e => (e.1 i, e.2 i) = (a, b)
    (H.card : ℝ) / T.card ≤ min (mass T (fun x => x i) a) (mass T (fun x => x i) b) := by
  intro T H
  have aux {e} (h : e ∈ H) :
      ((e.1 ∈ T ∧ e.2 ∈ T) ∧ TreeFlip G s e.1 e.2) ∧ (e.1 i = a ∧ e.2 i = b) :=
    ⟨mem_inversions.mp (mem_filter.mp h).1, Prod.mk.inj (mem_filter.mp h).2⟩
  apply le_min
  · unfold mass
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply Nat.cast_le.mpr
    refine card_le_card_of_injOn Prod.fst (fun e he =>
      mem_filter.mpr ⟨(aux he).1.1.1, (aux he).2.1⟩) ?_
    rintro ⟨x,y⟩ he ⟨w,z⟩ he' (rfl : x = w)
    obtain ⟨⟨⟨hx, hy⟩, hxy⟩, ha, hb⟩ := aux he
    obtain ⟨⟨⟨_, hz⟩, hxz⟩, _, hb'⟩ := aux he'
    exact Prod.ext rfl (treeFlip_unique hx hy hz hxy hxz hi
      (fun h => hne (ha.symm.trans (h.trans hb))) (hb.trans hb'.symm))
  · unfold mass
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply Nat.cast_le.mpr
    refine card_le_card_of_injOn Prod.snd (fun e he =>
      mem_filter.mpr ⟨(aux he).1.1.2, (aux he).2.2⟩) ?_
    rintro ⟨y,x⟩ he ⟨z,w⟩ he' (rfl : x = w)
    obtain ⟨⟨⟨hy, hx⟩, hyx⟩, ha, hb⟩ := aux he
    obtain ⟨⟨⟨hz, _⟩, hzx⟩, ha', _⟩ := aux he'
    exact Prod.ext (treeFlip_unique hx hy hz hyx.symm hzx.symm hi
      (fun h => hne (ha.symm.trans (h.symm.trans hb))) (ha.trans ha'.symm)) rfl

/-- Summing the directed hit estimate over the residual palette. -/
theorem site_cost (G : SimpleGraph V) [DecidableRel G.Adj] (L : V → Finset C)
    (σ : V → C) {i : V} (hi : i ∈ s) (u : C → ℝ) :
    let T := pinned G L s σ
    (∑ e ∈ inversions G L s σ, (u (e.1 i) - u (e.2 i)) ^ 2) / T.card ≤
      pairCost T (fun x => x i) (residual G L s σ i) u := by
  intro T
  let A := residual G L s σ i
  let X := fun e : (V → C) × (V → C) => (e.1 i, e.2 i)
  have hX : ∀ e ∈ inversions G L s σ, X e ∈ A ×ˢ A := by
    intro e he
    obtain ⟨⟨hx, hy⟩, _⟩ := mem_inversions.mp he
    exact mem_product.mpr ⟨mem_residual hx i, mem_residual hy i⟩
  rw [← sum_fiberwise_of_maps_to hX, sum_product, sum_div]
  refine sum_le_sum fun a _ => ?_
  rw [sum_div]
  refine sum_le_sum fun b _ => ?_
  let H := (inversions G L s σ).filter fun e => X e = (a, b)
  have hf (e) (he : e ∈ H) : (u (e.1 i) - u (e.2 i)) ^ 2 = (u a - u b) ^ 2 := by
    obtain ⟨ha, hb⟩ := Prod.mk.inj (mem_filter.mp he).2
    rw [ha, hb]
  rw [sum_congr rfl hf, sum_const, nsmul_eq_mul, ← div_mul_eq_mul_div]
  by_cases h : a = b
  · simp [h]
  · exact mul_le_mul_of_nonneg_right (hit_bound G L σ hi h) (sq_nonneg _)

omit [DecidableEq V] [Fintype V] in
/-- A single inversion, charged to its changed sites. -/
theorem inversion_cauchy (s : Finset V) (x y : V → C) (u : V → C → ℝ)
    (w : V → ℝ) (hw : ∀ i, 0 < w i) :
    ((∑ i ∈ s, u i (x i)) - (∑ i ∈ s, u i (y i))) ^ 2 /
      (∑ i ∈ changed s x y, w i) ≤ ∑ i ∈ s, (u i (x i) - u i (y i)) ^ 2 / w i := by
  have h (i : V) : (if x i ≠ y i then u i (x i) - u i (y i) else 0) =
      u i (x i) - u i (y i) := by by_cases hh : x i = y i <;> simp [hh]
  have h' (i : V) : (if x i ≠ y i then (u i (x i) - u i (y i)) ^ 2 / w i else 0) =
      (u i (x i) - u i (y i)) ^ 2 / w i := by by_cases hh : x i = y i <;> simp [hh]
  have hc := sq_sum_div_le_sum_sq_div (changed s x y)
    (fun i => u i (x i) - u i (y i)) (g := w) (fun i _ => hw i)
  rw [← sum_sub_distrib]
  simpa only [changed, sum_filter, h, h'] using hc

/-- Equation (4) of the endpoint proof on each pinned space, expressed
as an unnormalized sum over oriented legal tree inversions. -/
def TreeBound (G : SimpleGraph V) [DecidableRel G.Adj] (L : V → Finset C) : Prop :=
  ∀ (s : Finset V) (σ : V → C), σ ∈ Ω G L → ∀ f : (V → C) → ℝ,
    finVar (pinned G L s σ) f ≤
      (∑ e ∈ inversions G L s σ, (f e.1 - f e.2) ^ 2 /
        (∑ i ∈ changed s e.1 e.2, spare G L s σ i)) / (2 * (pinned G L s σ).card)

theorem pairBound_of_treeBound (hL : ∀ i, G.degree i + 2 ≤ (L i).card)
    (ht : TreeBound G L) : PairBound G L := by
  intro s σ hσ u
  have hw (i) : 0 < spare G L s σ i := lt_of_lt_of_le (by norm_num) (two_le_spare hL s σ i)
  refine (ht s σ hσ (fun x => ∑ i ∈ s, u i (x i))).trans ?_
  refine le_trans (div_le_div_of_nonneg_right (sum_le_sum fun e _ =>
    inversion_cauchy s e.1 e.2 u _ hw) (by positivity)) ?_
  rw [sum_comm, sum_div]
  refine sum_le_sum fun i hi => ?_
  rw [← sum_div]
  refine le_trans ?_ (div_le_div_of_nonneg_right (site_cost G L σ hi (u i))
    (mul_nonneg (by norm_num) (hw i).le))
  exact le_of_eq (by ring)

private theorem avoid_color (hL : ∀ i, G.degree i + 2 ≤ (L i).card)
    (x : V → C) (hx : x ∈ pinned G L s σ) (c : C) (B : Finset V) (hB : B ⊆ s) :
    ∃ y ∈ pinned G L s σ, (∀ i ∈ B, y i ≠ c) ∧ ∀ i ∉ B, y i = x i := by
  induction B using Finset.induction_on with
  | empty => exact ⟨x, hx, by simp, by simp⟩
  | @insert i B hi ih =>
    obtain ⟨y, hy, hav, he⟩ := ih (subset_trans (subset_insert _ _) hB)
    have ha : 2 ≤ (avail G L y i).card := by
      have h := availCard_ge_sub_degree G L y i
      unfold availCard at h
      have := hL i
      omega
    have hne : ((avail G L y i).erase c).Nonempty := by
      have : (avail G L y i).card - 1 ≤ ((avail G L y i).erase c).card :=
        pred_card_le_card_erase
      exact card_pos.mp (by omega)
    obtain ⟨b, hb⟩ := hne
    obtain ⟨hb', h₁⟩ := mem_erase.mp hb
    refine ⟨recolor y i b, mem_filter.mpr ⟨recolor_mem_Ω (mem_filter.mp hy).1 h₁, ?_⟩, ?_, ?_⟩
    · intro j hj
      have hji : j ≠ i := fun h => hj (h ▸ hB (mem_insert_self i B))
      simpa [recolor, hji] using (mem_filter.mp hy).2 j hj
    · intro j hj
      rcases mem_insert.mp hj with rfl | hj
      · simpa [recolor] using hb'
      · have hji : j ≠ i := fun h => hi (h ▸ hj)
        simpa [recolor, hji] using hav j hj
    · intro j hj
      simp only [mem_insert, not_or] at hj
      simpa [recolor, hj.1] using he j hj.2

/-- In any fiber, a function unchanged by every active tree flip is constant.
Induct on the sites still allowed to differ, using singleton inversions. -/
theorem constant_on_pinned (hL : ∀ i, G.degree i + 2 ≤ (L i).card)
    (f : (V → C) → ℝ)
    (hf : ∀ e ∈ inversions G L s σ, f e.1 = f e.2)
    (hx : x ∈ pinned G L s σ) (hy : y ∈ pinned G L s σ) : f x = f y := by
  suffices H : ∀ B ⊆ s, ∀ x ∈ pinned G L s σ, ∀ y ∈ pinned G L s σ,
      (∀ j ∉ B, x j = y j) → f x = f y from
    H s (Subset.rfl) x hx y hy fun j hj =>
      ((mem_filter.mp hx).2 j hj).trans ((mem_filter.mp hy).2 j hj).symm
  intro B
  induction B using Finset.induction_on with
  | empty =>
    intro _ x _ y _ he
    rw [show x = y from funext fun j => he j (notMem_empty _)]
  | @insert i B hi ih =>
    intro hB x hx y hy he
    have hBs := subset_trans (subset_insert i B) hB
    obtain ⟨z, hz, ha, hz'⟩ := avoid_color hL x hx (y i) B hBs
    have hav : y i ∈ avail G L z i := by
      obtain ⟨hl, hp⟩ := (mem_Ω_iff ..).mp (mem_filter.mp hy).1
      refine mem_filter.mpr ⟨hl i, fun j hij => ?_⟩
      by_cases hj : j ∈ B
      · exact ha j hj
      · have hji := (G.ne_of_adj hij).symm
        rw [hz' j hj, he j (by simp [hj, hji])]
        exact (hp _ _ hij).symm
    let w := recolor z i (y i)
    have his := hB (mem_insert_self i B)
    have hw : w ∈ pinned G L s σ := by
      refine mem_filter.mpr ⟨recolor_mem_Ω (mem_filter.mp hz).1 hav, fun j hj => ?_⟩
      have hji : j ≠ i := by rintro rfl; exact hj his
      simpa [w, recolor, hji] using (mem_filter.mp hz).2 j hj
    refine (ih hBs x hx z hz (fun j hj => (hz' j hj).symm)).trans
      (Eq.trans (b := f w) ?_ (ih hBs w hw y hy ?_))
    · by_cases h : z i = y i
      · simp [w, recolor, ← h]
      · have hd : changed s z w = {i} := by
          ext j
          by_cases hji : j = i <;> simp [changed, w, recolor, hji, h, his]
        apply hf (z, w)
        refine mem_inversions.mpr ⟨⟨hz, hw⟩, ?_⟩
        unfold TreeFlip
        rw [hd]
        constructor
        · rw [coe_singleton]
          exact SimpleGraph.IsTree.of_subsingleton
        · simp
    · intro j hj
      by_cases hji : j = i
      · simp [hji, w, recolor]
      · simp [w, recolor, hji, hz' j hj, he j (by simp [hji, hj])]

section Walsh

open Endpoint.Forest

variable {K S : Type*} [Fintype K] [Fintype S]

/-- Curvature (2) with component masses chosen equal to their spares. -/
def SpareCurvature (ψ : K → S → ℝ) (a : K → ℝ) : Prop :=
  ∀ h, cost a (slow ψ a h) ≤ 2 * ∑ i, (total ψ (slow ψ a h) i) ^ 2

/-- A direct inversion proof of the gap. The right hand side of the
potential equation is the centered test function. -/
theorem gap_of_curvature {ψ : K → S → ℝ} {a : K → ℝ}
    (ha : ∀ k, 0 < a k) (hc : SpareCurvature ψ a)
    (span : ∀ g : S → ℝ, ∑ i, g i = 0 → ∃ x, total ψ x = g)
    (f : S → ℝ) (m : ℝ) (hm : ∑ i, (f i - m) = 0) :
    ∑ i, (f i - m) ^ 2 ≤ 2 * ∑ k, (coeff ψ f k) ^ 2 / a k := by
  obtain ⟨x, hx⟩ := span (fun i => f i - m) hm
  obtain ⟨y, h, he, hy⟩ := exists_boundary ψ a x (fun k => (ha k).le)
  have ht := he.trans hx
  have hu : slow ψ a h = y := by
    funext k
    exact (div_eq_iff (ha k).ne').mpr (by rw [mul_comm, hy])
  have h₁ := hc h
  rw [hu, ht] at h₁
  have h₂ : ∑ k, coeff ψ f k * y k = ∑ i, (f i - m) ^ 2 := by
    rw [pairing, ht]
    calc
      _ = (∑ i, (f i - m) ^ 2) + (∑ i, (f i - m)) * m := by
        rw [sum_mul, ← sum_add_distrib]
        exact sum_congr rfl fun _ _ => by ring
      _ = _ := by rw [hm, zero_mul, add_zero]
  have h₃ : 4 * (∑ k, coeff ψ f k * y k) ≤
      4 * (∑ k, (coeff ψ f k) ^ 2 / a k) + cost a y := by
    unfold cost
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun k _ => ?_
    have hak := ha k
    field_simp
    linarith only [sq_nonneg (2 * coeff ψ f k - a k * y k)]
  linarith only [h₁, h₂, h₃]

/-- Grouping by the changed set charges each mode only to its chosen
tree. Parseval counts every marked tree, including all nonwinners. -/
theorem charge_trees {E : Type*} (A : Finset E) (D : E → Finset V)
    (T : K → Finset (Finset V)) (c : K → Finset V)
    (hc : ∀ k, c k ∈ T k) (u : K → ℝ) (w : Finset V → ℝ) (hw : ∀ d, 0 ≤ w d)
    (δ : E → ℝ) (hP : ∀ d : Finset V, ∑ e ∈ A with D e = d, (δ e) ^ 2 =
      4 * ∑ k with d ∈ T k, (u k) ^ 2) :
    4 * (∑ k, (u k) ^ 2 / w (c k)) ≤ ∑ e ∈ A, (δ e) ^ 2 / w (D e) := by
  rw [← sum_fiberwise univ c, ← sum_fiberwise A D, mul_sum]
  refine sum_le_sum fun d _ => ?_
  have he (e) (he : e ∈ A.filter (fun e => D e = d)) :
      (δ e) ^ 2 / w (D e) = (δ e) ^ 2 / w d := by rw [(mem_filter.mp he).2]
  have hk (k) (hk : k ∈ univ.filter (fun k => c k = d)) :
      (u k) ^ 2 / w (c k) = (u k) ^ 2 / w d := by rw [(mem_filter.mp hk).2]
  rw [sum_congr rfl hk, sum_congr rfl he, ← sum_div, ← sum_div, hP, ← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (hw d)
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  refine sum_le_sum_of_subset_of_nonneg ?_ fun k _ _ => sq_nonneg (u k)
  intro k hk
  exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hk).2 ▸ hc k⟩

private theorem span_of_kernel {ψ : K → S → ℝ}
    (hker : ∀ r : S → ℝ, coeff ψ r = 0 → ∃ c, ∀ i, r i = c)
    (g : S → ℝ) (hg : ∑ i, g i = 0) : ∃ x, total ψ x = g := by
  obtain ⟨y, x, he, hy⟩ := exists_boundary (fun i k => ψ k i)
    (fun _ => 1) g (fun _ => zero_le_one)
  have hx : total ψ x = y := funext fun i => by simpa [coeff, total] using (hy i).symm
  let r := fun i => y i - g i
  have hr : coeff ψ r = 0 := by
    funext k
    simp only [r, coeff, mul_sub, sum_sub_distrib, Pi.zero_apply]
    exact sub_eq_zero.mpr (congrFun he k)
  obtain ⟨c, hc⟩ := hker r hr
  have hr₁ : ∑ i, y i * r i = 0 := by rw [← hx, ← pairing, hr]; simp
  have hr₂ : ∑ i, g i * r i = 0 := by simp_rw [hc, ← sum_mul, hg, zero_mul]
  have hz : ∑ i, r i ^ 2 = 0 := by
    rw [← sub_self (0 : ℝ)] -- combine the two vanishing pairings
    conv_rhs => lhs; rw [← hr₁]
    conv_rhs => rhs; rw [← hr₂]
    rw [← sum_sub_distrib]
    exact sum_congr rfl fun i _ => by dsimp [r]; ring
  refine ⟨x, hx.trans (funext fun i => sub_eq_zero.mp ?_)⟩
  exact sq_eq_zero_iff.mp ((sum_eq_zero_iff_of_nonneg
    (fun i _ => sq_nonneg (r i))).mp hz i (mem_univ i))

/-- Explicit mode data required on each pinned space. -/
def WalshCurvature (G : SimpleGraph V) [DecidableRel G.Adj] (L : V → Finset C) : Prop :=
  ∀ (s : Finset V) (σ : V → C), σ ∈ Ω G L →
    let A := pinned G L s σ
    let w := fun d : Finset V => ∑ i ∈ d, spare G L s σ i
    ∃ (n : ℕ) (ψ : Fin n → (↥A → ℝ)) (T : Fin n → Finset (Finset V)) (c : Fin n → Finset V),
      Wins T w c ∧
      (∀ k, (c k).Nonempty) ∧
      (∀ (f : (V → C) → ℝ) (d : Finset V),
        (∑ e ∈ inversions G L s σ with changed s e.1 e.2 = d, (f e.1 - f e.2) ^ 2) =
          4 * ∑ k with d ∈ T k, (coeff ψ (fun x => f x.val) k) ^ 2) ∧
      SpareCurvature ψ (w ∘ c)


theorem treeBound_of_walshCurvature (hL : ∀ i, G.degree i + 2 ≤ (L i).card)
    (hW : WalshCurvature G L) : TreeBound G L := by
  intro s σ hσ f
  let A := pinned G L s σ
  let w := fun d : Finset V => ∑ i ∈ d, spare G L s σ i
  have hp : (0 : ℝ) < A.card := by exact_mod_cast card_pos.mpr (pinned_nonempty hσ s)
  have hsp (i) : 0 < spare G L s σ i := lt_of_lt_of_le (by norm_num) (two_le_spare hL s σ i)
  obtain ⟨n, ψ, T, c, hc, hn, hP, curv⟩ := hW s σ hσ
  have hker (r : ↥A → ℝ) (hr : coeff ψ r = 0) : ∃ c, ∀ i, r i = c := by
    classical
    let R := fun x => if hx : x ∈ A then r ⟨x, hx⟩ else 0
    have hR : (fun x : ↥A => R x.val) = r := by funext x; simp [R, x.property]
    have hflip : ∀ e ∈ inversions G L s σ, R e.1 = R e.2 := by
      intro e he
      have h := hP R (changed s e.1 e.2)
      rw [hR, hr] at h
      simp only [Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        sum_const_zero, mul_zero] at h
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((sum_eq_zero_iff_of_nonneg
        (fun e _ => sq_nonneg (R e.1 - R e.2))).mp h e (mem_filter.mpr ⟨he, rfl⟩)))
    refine ⟨R σ, fun x => ?_⟩
    rw [← congrFun hR x]
    exact constant_on_pinned hL R hflip x.property
      (mem_filter.mpr ⟨hσ, fun _ _ => rfl⟩)
  have span := span_of_kernel hker
  have ha (k) : 0 < (w ∘ c) k := sum_pos (fun i _ => hsp i) (hn k)
  let F := fun t : ↥A => f t.val
  have hm : ∑ t : ↥A, (F t - finE A f) = 0 := by
    rw [sum_coe_sort A (fun t => f t - finE A f), sum_sub_distrib, sum_const, nsmul_eq_mul,
      finE, mul_div_cancel₀ _ hp.ne', sub_self]
  have hg := gap_of_curvature ha curv span F _ hm
  have he := charge_trees (inversions G L s σ) (fun e => changed s e.1 e.2) T c
    (fun k => (hc k).1) (coeff ψ F) w (fun _ => sum_nonneg (fun i _ => (hsp i).le))
    (fun e => f e.1 - f e.2) (hP f)
  have hv : finVar A f = (∑ t : ↥A, (F t - finE A f) ^ 2) / A.card := by
    rw [sum_coe_sort A (fun t => (f t - finE A f) ^ 2)]
    simp only [finVar, finNormSq, finInner, finE, sq]
  rw [hv, ← div_div]
  apply div_le_div_of_nonneg_right _ hp.le
  exact (le_div_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr (by
    simp only [Function.comp_apply] at hg
    linarith only [hg, he])

theorem pairBound_of_walshCurvature (hL : ∀ i, G.degree i + 2 ≤ (L i).card)
    (hW : WalshCurvature G L) : PairBound G L :=
  pairBound_of_treeBound hL (treeBound_of_walshCurvature hL hW)

end Walsh

end Endpoint.Pinning
