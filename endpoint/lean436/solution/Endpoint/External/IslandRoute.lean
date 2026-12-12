import Endpoint.Tree
import Endpoint.Routing

/-! # Routes of single-site moves against tree inversions

A route is a list of proper colourings in which consecutive entries agree
off one site. Along a single-site step the heat-bath mean at that site is
unchanged, so the squared increment is charged to the departures of the
two states (`Routing.one_move`). Visits are counted on states, so no
conversion factor between moves and states is needed.

The comparison `variance_le_of_routes` takes a weighted family of routes
for every oriented tree inversion of the full space and returns the
variance bound with the product of the maximal length and the maximal
weighted number of visits to a state.
-/

open Finset ColoringFiveQuarters Endpoint.Pinning

namespace Endpoint.External

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Two colourings agree off at most one site. -/
def OneSite (y y' : V → ℕ) : Prop := ∃ v, ∀ u, u ≠ v → y u = y' u

variable (G : SimpleGraph V) [DecidableRel G.Adj] (L : V → Finset ℕ)

/-- A route of proper colourings from `x` to `x'`, one site at a time. -/
structure IsRoute (x x' : V → ℕ) (p : List (V → ℕ)) : Prop where
  head : p.head? = some x
  last : p.getLast? = some x'
  proper : ∀ y ∈ p, y ∈ Ω G L
  chain : p.IsChain OneSite

/-- Oriented tree inversions of the full space (no site pinned). -/
noncomputable def Inv : Finset ((V → ℕ) × (V → ℕ)) := by
  classical
  exact ((Ω G L) ×ˢ (Ω G L)).filter fun e => TreeFlip G univ e.1 e.2

/-- Total single-site departure of a state. -/
noncomputable def dep (f : (V → ℕ) → ℝ) (y : V → ℕ) : ℝ :=
  Routing.departure f (fun v => Pv G L v f) y

variable {G L}

theorem mem_Inv {e : (V → ℕ) × (V → ℕ)} :
    e ∈ Inv G L ↔ (e.1 ∈ Ω G L ∧ e.2 ∈ Ω G L) ∧ TreeFlip G univ e.1 e.2 := by
  classical
  unfold Inv
  exact mem_filter.trans (and_congr_left' mem_product)

/-- With nothing pinned, the pinned space is the full space. -/
private theorem route_pinned_univ (σ : V → ℕ) : pinned G L univ σ = Ω G L := by
  ext τ
  simp [pinned]

/-- With nothing pinned, the inversions of `Endpoint.Pinning` are `Inv`. -/
theorem inversions_univ (σ : V → ℕ) : inversions G L univ σ = Inv G L := by
  ext e
  rw [mem_inversions, mem_Inv, route_pinned_univ]

theorem dep_nonneg (f : (V → ℕ) → ℝ) (y : V → ℕ) : 0 ≤ dep G L f y :=
  Routing.departure_nonneg _ _ _

/-- The heat-bath mean at `v` only reads the other sites. -/
theorem Pv_eq_of_agree (f : (V → ℕ) → ℝ) {v : V} {y y' : V → ℕ}
    (h : ∀ u, u ≠ v → y u = y' u) : Pv G L v f y = Pv G L v f y' := by
  have ha : avail G L y v = avail G L y' v := by
    unfold avail
    refine Finset.filter_congr fun c _ => forall_congr' fun u => imp_congr_right fun hu => ?_
    rw [h u (G.ne_of_adj hu).symm]
  have hr : ∀ c, recolor y v c = recolor y' v c := by
    intro c
    funext u
    by_cases hu : u = v
    · subst hu; simp [recolor]
    · simp [recolor, hu, h u hu]
  unfold Pv availCard
  rw [ha]
  simp only [hr]

/-- Cauchy--Schwarz along one route (compare `Routing.along_path`). -/
theorem route_bound {x x' : V → ℕ} {p : List (V → ℕ)} (hp : IsRoute G L x x' p)
    (f : (V → ℕ) → ℝ) :
    (f x - f x') ^ 2 ≤ 4 * (p.length : ℝ) * (p.map (dep G L f)).sum := by
  obtain ⟨hh, hl, -, hc⟩ := hp
  obtain ⟨t, rfl⟩ : ∃ t, p = x :: t := by
    cases p with
    | nil => simp at hh
    | cons a t => simp at hh; exact ⟨t, by rw [hh]⟩
  have hc' := List.isChain_iff_getElem.mp hc
  let y : Fin (t.length + 1) → (V → ℕ) := fun r => (x :: t)[r.1]
  have hstep : ∀ r : Fin t.length, OneSite (y r.castSucc) (y r.succ) := by
    intro r
    exact hc' r.1 (by simp)
  choose step hstep using hstep
  have hmove : ∀ r : Fin t.length, (fun v => Pv G L v f) (step r) (y r.castSucc) =
      (fun v => Pv G L v f) (step r) (y r.succ) := fun r =>
    Pv_eq_of_agree f (hstep r)
  have ha := Routing.along_path f (fun v => Pv G L v f) y step hmove
  have h0 : y 0 = x := rfl
  have hlast : y (Fin.last t.length) = x' := by
    rw [List.getLast?_eq_getElem?] at hl
    simp only [List.length_cons, Nat.add_sub_cancel] at hl
    have hlt : t.length < (x :: t).length := by simp
    rw [List.getElem?_eq_getElem hlt] at hl
    exact Option.some_injective _ hl
  have hsum : ∑ r, Routing.departure f (fun v => Pv G L v f) (y r) =
      ((x :: t).map (dep G L f)).sum :=
    Fin.sum_univ_fun_getElem (x :: t) (dep G L f)
  rw [h0, hlast, hsum] at ha
  have hs : 0 ≤ ((x :: t).map (dep G L f)).sum := List.sum_nonneg (by
      intro a ha
      obtain ⟨b, -, rfl⟩ := List.mem_map.mp ha
      exact dep_nonneg f b)
  refine ha.trans ?_
  simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
  nlinarith

/-- The summed departures are the Dirichlet form (`Routing.singleton_departure`). -/
theorem sum_dep_eq (f : (V → ℕ) → ℝ) :
    ∑ y ∈ Ω G L, dep G L f y = ((Ω G L).card : ℝ) * finInner (Ω G L) f (Lop G L f) := by
  rw [← Routing.singleton_departure G L f]
  unfold finE dep
  by_cases h : (Ω G L).card = 0
  · rw [Finset.card_eq_zero.mp h]
    simp
  · have h' : ((Ω G L).card : ℝ) ≠ 0 := by exact_mod_cast h
    field_simp

/-- The tree-inversion inequality on the full space, using a spare of at
least two at every site and discarding the size of the tree. -/
theorem variance_le_inv (hL : ∀ v, G.degree v + 2 ≤ (L v).card) (hT : TreeBound G L)
    (f : (V → ℕ) → ℝ) :
    finVar (Ω G L) f ≤ (∑ e ∈ Inv G L, (f e.1 - f e.2) ^ 2) / (4 * (Ω G L).card) := by
  obtain ⟨σ, hσ⟩ := Ω_nonempty hL
  have h := hT univ σ hσ f
  rw [inversions_univ, route_pinned_univ] at h
  refine h.trans ?_
  have hN : (0 : ℝ) < (Ω G L).card := by exact_mod_cast Finset.card_pos.mpr ⟨σ, hσ⟩
  have hterm : ∀ e ∈ Inv G L, (f e.1 - f e.2) ^ 2 /
      (∑ i ∈ changed univ e.1 e.2, spare G L univ σ i) ≤ (f e.1 - f e.2) ^ 2 / 2 := by
    intro e he
    obtain ⟨-, htree⟩ := mem_Inv.mp he
    obtain ⟨⟨i, hi⟩⟩ := htree.1.connected.nonempty
    have hs : 2 ≤ ∑ j ∈ changed univ e.1 e.2, spare G L univ σ j :=
      (two_le_spare hL univ σ i).trans (single_le_sum
        (fun j _ => zero_le_two.trans (two_le_spare hL univ σ j)) (mem_coe.mp hi))
    exact div_le_div_of_nonneg_left (sq_nonneg _) (by norm_num) hs
  calc _ ≤ (∑ e ∈ Inv G L, (f e.1 - f e.2) ^ 2 / 2) / (2 * ((Ω G L).card : ℝ)) :=
        div_le_div_of_nonneg_right (sum_le_sum hterm) (by positivity)
    _ = _ := by
        rw [← sum_div]
        field_simp
        ring

omit [DecidableEq V] in
/-- A list of states inside `S`, summed through its visit counts. -/
private theorem route_sum_count {S : Finset (V → ℕ)} {l : List (V → ℕ)}
    (hl : ∀ y ∈ l, y ∈ S) (g : (V → ℕ) → ℝ) :
    (l.map g).sum = ∑ y ∈ S, (l.count y : ℝ) * g y := by
  rw [Finset.sum_list_map_count]
  rw [Finset.sum_subset (fun y hy => hl y (List.mem_toFinset.mp hy))]
  · simp only [nsmul_eq_mul]
  · intro y _ hy
    rw [List.count_eq_zero.mpr (by simpa using hy)]
    simp

/-- Weighted routes with bounded length and bounded visits to every state
give the variance bound. The routes for one inversion carry weights
summing to one; the visits count repetitions. -/
theorem variance_le_of_routes (hL : ∀ v, G.degree v + 2 ≤ (L v).card) (hT : TreeBound G L)
    {ι : Type*} (plans : (V → ℕ) × (V → ℕ) → Finset ι)
    (w : (V → ℕ) × (V → ℕ) → ι → ℝ) (path : (V → ℕ) × (V → ℕ) → ι → List (V → ℕ))
    {Λ M : ℝ} (hΛ : 0 ≤ Λ)
    (hw : ∀ e ∈ Inv G L, ∀ i ∈ plans e, 0 ≤ w e i)
    (hsum : ∀ e ∈ Inv G L, ∑ i ∈ plans e, w e i = 1)
    (hroute : ∀ e ∈ Inv G L, ∀ i ∈ plans e, IsRoute G L e.1 e.2 (path e i))
    (hlen : ∀ e ∈ Inv G L, ∀ i ∈ plans e, ((path e i).length : ℝ) ≤ Λ)
    (hvis : ∀ y ∈ Ω G L,
      ∑ e ∈ Inv G L, ∑ i ∈ plans e, w e i * ((path e i).count y : ℝ) ≤ M)
    (f : (V → ℕ) → ℝ) :
    finVar (Ω G L) f ≤ Λ * M * finInner (Ω G L) f (Lop G L f) := by
  obtain ⟨σ, hσ⟩ := Ω_nonempty hL
  have hN : (0 : ℝ) < (Ω G L).card := by exact_mod_cast Finset.card_pos.mpr ⟨σ, hσ⟩
  have h4Λ : (0 : ℝ) ≤ 4 * Λ := by linarith
  have hedge : ∀ e ∈ Inv G L, (f e.1 - f e.2) ^ 2 ≤
      4 * Λ * ∑ y ∈ Ω G L, dep G L f y * ∑ i ∈ plans e, w e i * ((path e i).count y : ℝ) := by
    intro e he
    calc (f e.1 - f e.2) ^ 2 = ∑ i ∈ plans e, w e i * (f e.1 - f e.2) ^ 2 := by
          rw [← sum_mul, hsum e he, one_mul]
      _ ≤ ∑ i ∈ plans e, w e i *
            (4 * Λ * ∑ y ∈ Ω G L, ((path e i).count y : ℝ) * dep G L f y) := by
          refine sum_le_sum fun i hi => mul_le_mul_of_nonneg_left ?_ (hw e he i hi)
          have hr := hroute e he i hi
          rw [← route_sum_count hr.proper (dep G L f)]
          have hs : 0 ≤ ((path e i).map (dep G L f)).sum := List.sum_nonneg (by
            intro a ha
            obtain ⟨b, -, rfl⟩ := List.mem_map.mp ha
            exact dep_nonneg f b)
          refine (route_bound hr f).trans (mul_le_mul_of_nonneg_right ?_ hs)
          linarith [hlen e he i hi]
      _ = _ := by
          simp only [mul_sum]
          rw [sum_comm]
          exact sum_congr rfl fun y _ => sum_congr rfl fun i _ => by ring
  have htot : ∑ e ∈ Inv G L, (f e.1 - f e.2) ^ 2 ≤
      4 * Λ * (M * ((Ω G L).card * finInner (Ω G L) f (Lop G L f))) := by
    calc _ ≤ ∑ e ∈ Inv G L, 4 * Λ * ∑ y ∈ Ω G L,
            dep G L f y * ∑ i ∈ plans e, w e i * ((path e i).count y : ℝ) := sum_le_sum hedge
      _ = 4 * Λ * ∑ y ∈ Ω G L, dep G L f y *
            ∑ e ∈ Inv G L, ∑ i ∈ plans e, w e i * ((path e i).count y : ℝ) := by
          rw [← mul_sum]
          congr 1
          simp only [mul_sum]
          exact sum_comm
      _ ≤ 4 * Λ * ∑ y ∈ Ω G L, dep G L f y * M :=
          mul_le_mul_of_nonneg_left (sum_le_sum fun y hy =>
            mul_le_mul_of_nonneg_left (hvis y hy) (dep_nonneg f y)) h4Λ
      _ = _ := by
          rw [← sum_mul, sum_dep_eq]
          ring
  refine (variance_le_inv hL hT f).trans ?_
  rw [div_le_iff₀ (by positivity)]
  exact htot.trans (le_of_eq (by ring))

end Endpoint.External
