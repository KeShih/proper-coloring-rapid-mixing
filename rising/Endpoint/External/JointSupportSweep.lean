import Endpoint.External.JointSupportDefs

/-! # The killed singleton sweep

At a singleton `s` the heat bath `heat s` redraws the colour of `s`
uniformly among the `A_s` colours absent from `N(s)`; `killedHeat θ s` kills
the path (zero row) when `A_s < θ`. A sweep visits the sites of a list once,
in order; the round sweeps use the floors `θ_s = a_s q` and visit every
singleton once, in the fixed order `order D = S.toList`.

An island `Y` is broad (`Broad β Y a b x`) if for each colour of the pair at
least `β q` rows of `Y` permit it under the exterior of `x`. The incidence
`T_i^Y = Σ_{j ≠ i} Σ_{v ∈ Z_j} d_i(v)` from other islands (`incidence`) is
fixed during a sweep. `ell D y = Σ_{s ∈ N(y) ∩ S} 2/(a_s q)` and `eq:broad` is
`broad_sum`.
-/

open Finset ColoringFiveQuarters

namespace Endpoint.External.JointSupport

noncomputable section

variable {W : Type*} [Fintype W] [DecidableEq W] (G : SimpleGraph W) [DecidableRel G.Adj]
  (q : ℕ)

/-- The heat bath at `s`: uniform over the colourings agreeing with `x` off `s`. -/
def heat (s : W) : St G q → St G q → ℝ := fun x y =>
  if ∀ v, v ≠ s → y.1 v = x.1 v then 1 / (palette G q x.1 s : ℝ) else 0

/-- The heat bath at `s`, killed when the current palette is below `θ`. -/
def killedHeat (θ : ℝ) (s : W) : St G q → St G q → ℝ := fun x y =>
  if θ ≤ (palette G q x.1 s : ℝ) then heat G q s x y else 0

/-- A killed sweep over the sites of `l`, in order, with floors `θ`. -/
def sweep (θ : W → ℝ) (l : List W) : St G q → St G q → ℝ :=
  chain (l.map fun s => killedHeat G q (θ s) s)

/-- The rows of `Y` permitting colour `c` under the exterior of `x`. -/
def permits (Y : Finset W) (x : W → ℕ) (c : ℕ) : Finset W :=
  Y.filter fun y => ∀ v, v ∉ Y → G.Adj y v → x v ≠ c

/-- `Y` is broad: each colour of the pair is permitted on at least `β q` rows. -/
def Broad (β : ℝ) (Y : Finset W) (a b : ℕ) (x : W → ℕ) : Prop :=
  β * q ≤ ((permits G Y x a).card : ℝ) ∧ β * q ≤ ((permits G Y x b).card : ℝ)

instance (β : ℝ) (Y : Finset W) (a b : ℕ) (x : W → ℕ) : Decidable (Broad G q β Y a b x) := by
  unfold Broad; infer_instance

variable {q} in
/-- The incidence `T_i^Y = Σ_{j ≠ i} Σ_{v ∈ Z_j} d_i(v)` from users of the pair in
other islands. -/
def incidence (F : Fine.Setting G q) (a b : ℕ) (i : Fin F.N) (x : W → ℕ) : ℕ :=
  ∑ j ∈ univ.erase i, ∑ v ∈ (F.Y j).filter (fun v => x v = a ∨ x v = b), Fine.degIn G (F.Y i) v

variable {G q}

/-- The fixed visiting order of the singletons. -/
def order (D : Data G q) : List W := D.F.S.toList

/-- `ℓ_y = Σ_{s ∈ N(y) ∩ S} 2 / (a_s q)`. -/
def ell (D : Data G q) (y : W) : ℝ := ∑ s ∈ G.neighborFinset y ∩ D.F.S, 2 / roundFloor D s

theorem heat_nonneg (s : W) (x y : St G q) : 0 ≤ heat G q s x y := by
  unfold heat
  split <;> positivity

omit [DecidableEq W] in
/-- The available colours at `s` depend only on the colours off `s`. -/
private theorem avail_congr_off {s : W} {x y : W → ℕ} (h : ∀ v, v ≠ s → y v = x v) :
    avail G (unifList q) y s = avail G (unifList q) x s := by
  unfold avail
  refine Finset.filter_congr fun c _ => ?_
  constructor <;> intro hc u hu
  · rw [← h u (G.ne_of_adj hu).symm]; exact hc u hu
  · rw [h u (G.ne_of_adj hu).symm]; exact hc u hu

/-- The heat bath is stochastic. -/
theorem heat_row (s : W) (x : St G q) : ∑ y, heat G q s x y = 1 := by
  unfold heat
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hcard : (univ.filter fun y : St G q => ∀ v, v ≠ s → y.1 v = x.1 v).card =
      palette G q x.1 s := by
    unfold palette availCard
    symm
    refine Finset.card_bij (fun c hc => (⟨recolor x.1 s c, recolor_mem_Ω x.2 hc⟩ : St G q))
      ?_ ?_ ?_
    · intro c hc
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, fun v hv => ?_⟩
      simp [recolor, Function.update, hv]
    · intro c1 h1 c2 h2 heq
      have := congrArg (fun y : St G q => y.1 s) heq
      simpa [recolor] using this
    · intro y hy
      rw [Finset.mem_filter] at hy
      refine ⟨y.1 s, ?_, ?_⟩
      · rw [← avail_congr_off hy.2]
        exact self_mem_avail y.2 s
      · apply Subtype.ext
        funext v
        by_cases hv : v = s
        · subst hv; simp [recolor]
        · simp [recolor, Function.update, hv, hy.2 v hv]
  have hpos : (0 : ℝ) < palette G q x.1 s := by
    unfold palette
    exact_mod_cast availCard_pos x.2 s
  rw [hcard]
  field_simp

/-- The heat bath is symmetric (reversible for the uniform law). -/
theorem heat_symm (s : W) (x y : St G q) : heat G q s x y = heat G q s y x := by
  unfold heat
  by_cases h : ∀ v, v ≠ s → y.1 v = x.1 v
  · have h' : ∀ v, v ≠ s → x.1 v = y.1 v := fun v hv => (h v hv).symm
    rw [if_pos h, if_pos h']
    unfold palette availCard
    rw [avail_congr_off h]
  · have h' : ¬ ∀ v, v ≠ s → x.1 v = y.1 v := fun h' => h fun v hv => (h' v hv).symm
    rw [if_neg h, if_neg h']

theorem killedHeat_subMarkov (θ : ℝ) (s : W) : SubMarkov (killedHeat G q θ s) := by
  refine ⟨fun x y => ?_, fun x => ?_⟩
  · unfold killedHeat
    split
    · exact heat_nonneg s x y
    · exact le_refl 0
  · by_cases hθ : θ ≤ (palette G q x.1 s : ℝ)
    · simp only [killedHeat, if_pos hθ]
      rw [heat_row]
    · simp only [killedHeat, if_neg hθ, Finset.sum_const_zero]
      norm_num

theorem sweep_subMarkov (θ : W → ℝ) (l : List W) : SubMarkov (sweep G q θ l) := by
  unfold sweep
  apply SubMarkov.chain'
  intro K hK
  rw [List.mem_map] at hK
  obtain ⟨s, _, rfl⟩ := hK
  exact killedHeat_subMarkov _ _

/-- A sweep changes only the visited sites. -/
theorem sweep_frozen (θ : W → ℝ) (l : List W) {x y : St G q} (h : sweep G q θ l x y ≠ 0) :
    ∀ v, v ∉ l → y.1 v = x.1 v := by
  induction l generalizing x with
  | nil =>
    intro v _
    simp only [sweep, List.map_nil, chain, kid] at h
    split_ifs at h with hxy
    · rw [hxy]
    · exact absurd rfl h
  | cons s l ih =>
    intro v hv
    simp only [sweep, List.map_cons, chain, kcomp] at h
    obtain ⟨z, _, hz⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    have h1 : killedHeat G q (θ s) s x z ≠ 0 := left_ne_zero_of_mul hz
    have h2 : sweep G q θ l z y ≠ 0 := right_ne_zero_of_mul hz
    rw [List.mem_cons, not_or] at hv
    have e1 : y.1 v = z.1 v := ih h2 v hv.2
    have e2 : z.1 v = x.1 v := by
      unfold killedHeat heat at h1
      split_ifs at h1 with ha hb
      · exact hb v hv.1
      · exact absurd rfl h1
      · exact absurd rfl h1
    rw [e1, e2]

/-- Breadth depends only on the exterior of the island. -/
theorem broad_congr {β : ℝ} {Y : Finset W} {a b : ℕ} {x y : W → ℕ}
    (h : ∀ v, v ∉ Y → x v = y v) : Broad G q β Y a b x ↔ Broad G q β Y a b y := by
  have hp : ∀ c, permits G Y x c = permits G Y y c := by
    intro c
    unfold permits
    refine Finset.filter_congr fun w _ => ?_
    constructor <;> intro hw v hv hadj
    · rw [← h v hv]; exact hw v hv hadj
    · rw [h v hv]; exact hw v hv hadj
  unfold Broad
  rw [hp a, hp b]

/-- The incidence depends only on the colours of the other islands. -/
theorem incidence_congr (F : Fine.Setting G q) (a b : ℕ) (i : Fin F.N) {x y : W → ℕ}
    (h : ∀ j, j ≠ i → ∀ v ∈ F.Y j, x v = y v) : incidence G F a b i x = incidence G F a b i y := by
  unfold incidence
  refine Finset.sum_congr rfl fun j hj => ?_
  have hji : j ≠ i := Finset.ne_of_mem_erase hj
  refine Finset.sum_congr (Finset.filter_congr fun v hv => ?_) fun _ _ => rfl
  rw [h j hji v hv]

/-- `eq:broad`: `Σ_{y ∈ Y_i} ℓ_y ≤ L₀ q`, from `e(Y_i, H') ≤ 5χq²` and the boundary
bound `e(Y_i, V \ Y_i) ≤ b_L(η) q²`. -/
theorem broad_sum (D : Data G q) (hq : 0 < q) (i : Fin D.F.N) :
    ∑ y ∈ D.F.Y i, ell D y ≤ L0 D * q := by
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq
  have hb0 := D.b0_pos
  have hχ := D.F.χpos
  have hbL := D.bL_pos
  have hη := D.F.ηpos
  set c1 : ℝ := 2 / (D.b0 * D.F.χ * q) with hc1def
  set c2 : ℝ := 2 / (D.bL * q) with hc2def
  have hc1 : 0 ≤ c1 := by positivity
  have hc2 : 0 ≤ c2 := by positivity
  have key : ∀ y ∈ D.F.Y i, ell D y ≤
      c1 * (Fine.degIn G D.F.Hprime y : ℝ) + c2 * (Fine.degIn G (D.F.Y i)ᶜ y : ℝ) := by
    intro y hy
    unfold ell
    rw [← Finset.sum_filter_add_sum_filter_not _ (fun s => s ∈ D.F.Hprime)]
    have e1 : ∑ s ∈ (G.neighborFinset y ∩ D.F.S).filter (fun s => s ∈ D.F.Hprime),
        2 / roundFloor D s =
        ∑ s ∈ (G.neighborFinset y ∩ D.F.S).filter (fun s => s ∈ D.F.Hprime), c1 := by
      refine Finset.sum_congr rfl fun s hs => ?_
      have hs' : s ∈ D.F.Hprime := (Finset.mem_filter.mp hs).2
      simp only [roundFloor, Data.floor, if_pos hs', c1]
    have e2 : ∑ s ∈ (G.neighborFinset y ∩ D.F.S).filter (fun s => ¬ s ∈ D.F.Hprime),
        2 / roundFloor D s =
        ∑ s ∈ (G.neighborFinset y ∩ D.F.S).filter (fun s => ¬ s ∈ D.F.Hprime), c2 := by
      refine Finset.sum_congr rfl fun s hs => ?_
      have hs' : s ∉ D.F.Hprime := (Finset.mem_filter.mp hs).2
      simp only [roundFloor, Data.floor, if_neg hs', c2]
    rw [e1, e2, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
    have k1 : ((G.neighborFinset y ∩ D.F.S).filter (fun s => s ∈ D.F.Hprime)).card ≤
        Fine.degIn G D.F.Hprime y := by
      unfold Fine.degIn
      refine Finset.card_le_card fun s hs => ?_
      rw [Finset.mem_filter, Finset.mem_inter] at hs
      exact Finset.mem_inter.mpr ⟨hs.1.1, hs.2⟩
    have k2 : ((G.neighborFinset y ∩ D.F.S).filter (fun s => ¬ s ∈ D.F.Hprime)).card ≤
        Fine.degIn G (D.F.Y i)ᶜ y := by
      unfold Fine.degIn
      refine Finset.card_le_card fun s hs => ?_
      rw [Finset.mem_filter, Finset.mem_inter] at hs
      refine Finset.mem_inter.mpr ⟨hs.1.1, Finset.mem_compl.mpr fun hsY => ?_⟩
      exact Finset.disjoint_left.mp (D.F.singles i) hsY hs.1.2
    have k1' : (((G.neighborFinset y ∩ D.F.S).filter (fun s => s ∈ D.F.Hprime)).card : ℝ) ≤
        Fine.degIn G D.F.Hprime y := by exact_mod_cast k1
    have k2' : (((G.neighborFinset y ∩ D.F.S).filter (fun s => ¬ s ∈ D.F.Hprime)).card : ℝ) ≤
        Fine.degIn G (D.F.Y i)ᶜ y := by exact_mod_cast k2
    nlinarith
  have hsum := Finset.sum_le_sum key
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum
  have hE1 : (∑ y ∈ D.F.Y i, (Fine.degIn G D.F.Hprime y : ℝ)) =
      (Fine.edgesTo G (D.F.Y i) D.F.Hprime : ℝ) := by
    unfold Fine.edgesTo; push_cast; rfl
  have hE2 : (∑ y ∈ D.F.Y i, (Fine.degIn G (D.F.Y i)ᶜ y : ℝ)) =
      (Fine.edgesTo G (D.F.Y i) (D.F.Y i)ᶜ : ℝ) := by
    unfold Fine.edgesTo; push_cast; rfl
  rw [hE1, hE2] at hsum
  have b1 := D.hprime i
  have b2 := D.F.boundary i
  have hseed := D.seed
  have b2' : (Fine.edgesTo G (D.F.Y i) (D.F.Y i)ᶜ : ℝ) ≤ D.bL * (q : ℝ) ^ 2 := by
    calc (Fine.edgesTo G (D.F.Y i) (D.F.Y i)ᶜ : ℝ) ≤ (3 + 2 / D.F.η) * D.F.χ * q ^ 2 := b2
      _ ≤ D.bL * (q : ℝ) ^ 2 := by gcongr
  have t1 : c1 * (Fine.edgesTo G (D.F.Y i) D.F.Hprime : ℝ) ≤ 10 / D.b0 * q := by
    calc c1 * (Fine.edgesTo G (D.F.Y i) D.F.Hprime : ℝ) ≤ c1 * (5 * D.F.χ * (q : ℝ) ^ 2) := by
          gcongr
      _ = 10 / D.b0 * q := by rw [hc1def]; field_simp; ring
  have t2 : c2 * (Fine.edgesTo G (D.F.Y i) (D.F.Y i)ᶜ : ℝ) ≤ 2 * q := by
    calc c2 * (Fine.edgesTo G (D.F.Y i) (D.F.Y i)ᶜ : ℝ) ≤ c2 * (D.bL * (q : ℝ) ^ 2) := by
          gcongr
      _ = 2 * q := by rw [hc2def]; field_simp
  unfold L0
  linarith

end

end Endpoint.External.JointSupport
