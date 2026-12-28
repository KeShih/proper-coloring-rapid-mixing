import Proofs.EstSepBound
import Proofs.EstWeighted
import Proofs.EstTheta

set_option autoImplicit false
noncomputable section
open scoped Classical
namespace Forest.Est
open Forest Forest.Estimator

/-!
# Est: a fill keeping a fraction `θ/2` of the weight (proof of Lemma 11.3)

`paper/v4/main.tex`, proof of Lemma 11.3 (`count:weighted`): "At a successful visit to a
tight site, a fill avoiding conflicts in `F` costs nothing. Otherwise there are at least
`g_i ≥ 1` colors avoiding these conflicts at the receiving site `i`. Each edge outside `F`
charges its penalty to at most one of them. By (eq:room) some color therefore incurs factors
`b_j ∈ [θ,1]` with `∑_j (1-b_j) ≤ 1+θΔ`. For any such factors `∏_j b_j ≥ θ/2`."

Here `F = s.hardEdges`, `g_i = |L_i| - d_F(i)` and `Δ = d_F(i)`.

* `theta_room_le_half`: `θ (d_F(v) + 1) ≤ 1/2`.
* `fill_half_theta`: if some color of `L_v` avoids the colors `z` puts on the `F[U]`-neighbours
  of `v`, then one such color `c` keeps the product of the target factors at `v` above `θ/2`.

Proof.  For a missing color `c`, the edges of `F` at `v` carry factor `1` (their other end has
a color different from `c`), and an edge `e ∉ F` at `v` carries `target e` exactly when the
other end has color `c`.  So the product is `∏_{e ∈ N_c} target e`, where `N_c` is the set of
non-hard active edges in `U` at `v` whose other end has color `c` (`fi_N`).  At a tight site
all these targets are `1`.  Otherwise the sets `N_c` are disjoint, their penalties
`1 - target e ≤ 1 - β e` sum to at most the (eq:room) bound `g + θ d`, and there are at least
`g ≥ 1` missing colors, so one of them has penalty at most `1 + θ d`; `half_theta_le_prod`
finishes.
-/

/-! ## The numerical condition -/

/-- `θ (d_F(v) + 1) ≤ 1/2`: since `θ = η / (64 (n+1)(m+1))` and `d_F(v) ≤ n`. -/
theorem theta_room_le_half (s : Estimator.Setup) (hη0 : 0 < s.η) (hη1 : s.η < 1)
    (v : Fin s.g.n) : s.θ * ((hardDeg s v : ℚ) + 1) ≤ 1 / 2 := by
  have hnat : hardDeg s v ≤ s.g.n := by
    rw [hardDeg_eq]
    have h := Finset.card_le_univ (hardNbr s v)
    rwa [Fintype.card_fin] at h
  have hn : (hardDeg s v : ℚ) ≤ (s.g.n : ℚ) := by exact_mod_cast hnat
  have hm : (0 : ℚ) ≤ (s.g.activeEdges.card : ℚ) := by positivity
  have hd : (0 : ℚ) ≤ (hardDeg s v : ℚ) := by positivity
  have hn0 : (0 : ℚ) ≤ (s.g.n : ℚ) := by positivity
  unfold Estimator.Setup.θ
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_right hη1.le (by positivity : (0 : ℚ) ≤ (hardDeg s v : ℚ) + 1),
    mul_nonneg (by positivity : (0 : ℚ) ≤ (s.g.n : ℚ) + 1) hm]

/-! ## Edges at the receiving site -/

/-- The other endpoint of an edge at `v`. -/
def fi_other {n : ℕ} (v : Fin n) (e : Fin n × Fin n) : Fin n :=
  if e.1 = v then e.2 else e.1

/-- The non-hard active edges inside `U` at `v`. -/
def fi_M (s : Estimator.Setup) (U : Finset (Fin s.g.n)) (v : Fin s.g.n) :
    Finset (Fin s.g.n × Fin s.g.n) :=
  (onSet s.g.activeEdges U).filter (fun e => (e.1 = v ∨ e.2 = v) ∧ e ∉ s.hardEdges)

/-- Those whose other end has color `c` under `z`. -/
def fi_N (s : Estimator.Setup) (U : Finset (Fin s.g.n)) (v : Fin s.g.n)
    (z : Fin s.g.n → ℕ) (c : ℕ) : Finset (Fin s.g.n × Fin s.g.n) :=
  (fi_M s U v).filter (fun e => z (fi_other v e) = c)

theorem fi_mem_M {s : Estimator.Setup} {U : Finset (Fin s.g.n)} {v : Fin s.g.n}
    {e : Fin s.g.n × Fin s.g.n} :
    e ∈ fi_M s U v ↔
      e ∈ onSet s.g.activeEdges U ∧ (e.1 = v ∨ e.2 = v) ∧ e ∉ s.hardEdges := by
  unfold fi_M
  exact Finset.mem_filter

theorem fi_mem_N {s : Estimator.Setup} {U : Finset (Fin s.g.n)} {v : Fin s.g.n}
    {z : Fin s.g.n → ℕ} {c : ℕ} {e : Fin s.g.n × Fin s.g.n} :
    e ∈ fi_N s U v z c ↔ e ∈ fi_M s U v ∧ z (fi_other v e) = c := by
  unfold fi_N
  exact Finset.mem_filter

theorem fi_M_active {s : Estimator.Setup} {U : Finset (Fin s.g.n)} {v : Fin s.g.n}
    {e : Fin s.g.n × Fin s.g.n} (he : e ∈ fi_M s U v) : e ∈ s.g.activeEdges :=
  ((pf_mem_onSet _ _ _).mp (fi_mem_M.mp he).1).1

/-- An active edge outside `F` is not an `F`-adjacency in either orientation. -/
theorem fi_not_adjacent {s : Estimator.Setup} {e : Fin s.g.n × Fin s.g.n}
    (he : e ∈ s.g.activeEdges) (hnot : e ∉ s.hardEdges) :
    ¬ adjacent s.hardEdges e.1 e.2 := by
  rintro (h | h)
  · exact hnot h
  · have h1 : e.2 < e.1 := (Finset.mem_filter.mp (hard_subset_active h)).2.1
    have h2 : e.1 < e.2 := (Finset.mem_filter.mp he).2.1
    exact absurd (lt_trans h1 h2) (lt_irrefl _)

/-- After filling `v` with `c`, the two ends of an edge at `v` agree iff the other end has
color `c`. -/
theorem fi_upd {n : ℕ} (z : Fin n → ℕ) {v : Fin n} {c : ℕ} {e : Fin n × Fin n}
    (hne : e.1 ≠ e.2) (hat : e.1 = v ∨ e.2 = v) :
    Function.update z v c e.1 = Function.update z v c e.2 ↔ z (fi_other v e) = c := by
  unfold fi_other
  by_cases h1 : e.1 = v
  · have h2 : e.2 ≠ v := fun h => hne (h1.trans h.symm)
    rw [if_pos h1, h1, Function.update_self, Function.update_of_ne h2]
    exact eq_comm
  · have h2 : e.2 = v := hat.resolve_left h1
    rw [if_neg h1, h2, Function.update_self, Function.update_of_ne h1]

/-- The other end of an edge of `F[U]` at `v` is an `F[U]`-neighbour of `v`. -/
theorem fi_other_mem_nbV {n : ℕ} {E : EdgeSet n} {U : Finset (Fin n)} {v : Fin n}
    {e : Fin n × Fin n} (he : e ∈ onSet E U) (hat : e.1 = v ∨ e.2 = v) :
    fi_other v e ∈ nbV E U v := by
  unfold fi_other
  by_cases h1 : e.1 = v
  · rw [if_pos h1, ← h1]
    exact snd_mem_nbV he
  · rw [if_neg h1, ← hat.resolve_left h1]
    exact fst_mem_nbV he

/-- The target factor of an active edge lies between `β` and `1`. -/
theorem fi_beta_le_target (s : Estimator.Setup) (hvalid : s.g.valid)
    {e : Fin s.g.n × Fin s.g.n} (he : e ∈ s.g.activeEdges) :
    s.g.β e.1 e.2 ≤ s.target e.1 e.2 ∧ s.target e.1 e.2 ≤ 1 := by
  have hb := sb_beta_bounds s hvalid (adj_of_mem_activeEdges he)
  rcases sb_target_cases s e.1 e.2 with h | h <;> rw [h]
  · exact ⟨hb.2, le_rfl⟩
  · exact ⟨le_rfl, hb.2⟩

/-- The target factor of a non-hard active edge lies in `[θ, 1]`. -/
theorem fi_target_bounds (s : Estimator.Setup) (hvalid : s.g.valid) (hη1 : s.η < 1)
    {U : Finset (Fin s.g.n)} {v : Fin s.g.n} {z : Fin s.g.n → ℕ} {c : ℕ}
    {e : Fin s.g.n × Fin s.g.n} (he : e ∈ fi_N s U v z c) :
    s.θ ≤ s.target e.1 e.2 ∧ s.target e.1 e.2 ≤ 1 := by
  obtain ⟨hM, -⟩ := fi_mem_N.mp he
  obtain ⟨-, -, hnh⟩ := fi_mem_M.mp hM
  have heA := fi_M_active hM
  have hb := sb_beta_bounds s hvalid (adj_of_mem_activeEdges heA)
  have hθ : s.θ ≤ s.g.β e.1 e.2 := by
    by_contra hlt
    apply hnh
    unfold Estimator.Setup.hardEdges
    exact Finset.mem_filter.mpr ⟨heA, lt_of_not_ge hlt⟩
  rcases sb_target_cases s e.1 e.2 with h | h <;> rw [h]
  · exact ⟨(theta_lt_one s hη1).le, le_rfl⟩
  · exact ⟨hθ, hb.2⟩

/-- At a tight site every target factor in `N_c` is `1`. -/
theorem fi_target_tight (s : Estimator.Setup) {U : Finset (Fin s.g.n)} {v : Fin s.g.n}
    {z : Fin s.g.n → ℕ} {c : ℕ} (ht : s.tight v) {e : Fin s.g.n × Fin s.g.n}
    (he : e ∈ fi_N s U v z c) : s.target e.1 e.2 = 1 := by
  obtain ⟨hM, -⟩ := fi_mem_N.mp he
  obtain ⟨-, hat, hnh⟩ := fi_mem_M.mp hM
  have hna := fi_not_adjacent (fi_M_active hM) hnh
  have htt : s.tight e.1 ∨ s.tight e.2 := by
    rcases hat with h | h
    · left
      rw [h]
      exact ht
    · right
      rw [h]
      exact ht
  unfold Estimator.Setup.target
  rw [if_pos ⟨hna, htt⟩]

/-- **Factor analysis.**  For a color `c` missing from the `F[U]`-neighbours of `v`, the
product of the factors at `v` after filling `v` with `c` is `∏_{e ∈ N_c} target e`. -/
theorem fi_prod_eq (s : Estimator.Setup) (U : Finset (Fin s.g.n)) (v : Fin s.g.n)
    (z : Fin s.g.n → ℕ) (c : ℕ) (hc : c ∉ (nbV s.hardEdges U v).image z) :
    (∏ e ∈ onSet s.g.activeEdges U, if e.1 = v ∨ e.2 = v then
        sep_w s e (Function.update z v c e.1) (Function.update z v c e.2) else 1)
      = ∏ e ∈ fi_N s U v z c, s.target e.1 e.2 := by
  have hsub : fi_N s U v z c ⊆ onSet s.g.activeEdges U :=
    fun e he => (fi_mem_M.mp (fi_mem_N.mp he).1).1
  have hout : ∀ e ∈ onSet s.g.activeEdges U, e ∉ fi_N s U v z c →
      (if e.1 = v ∨ e.2 = v then
        sep_w s e (Function.update z v c e.1) (Function.update z v c e.2) else 1) = 1 := by
    intro e hon hnN
    by_cases hat : e.1 = v ∨ e.2 = v
    · rw [if_pos hat]
      obtain ⟨heA, h1U, h2U⟩ := (pf_mem_onSet _ _ _).mp hon
      have hne := ne_of_mem_activeEdges heA
      simp only [sep_w]
      rw [if_neg]
      intro heq
      have hz := (fi_upd z hne hat).mp heq
      by_cases hh : e ∈ s.hardEdges
      · have heF : e ∈ onSet s.hardEdges U := (pf_mem_onSet _ _ _).mpr ⟨hh, h1U, h2U⟩
        exact hc (Finset.mem_image.mpr ⟨_, fi_other_mem_nbV heF hat, hz⟩)
      · exact hnN (fi_mem_N.mpr ⟨fi_mem_M.mpr ⟨hon, hat, hh⟩, hz⟩)
    · rw [if_neg hat]
  rw [← Finset.prod_subset hsub hout]
  refine Finset.prod_congr rfl (fun e he => ?_)
  obtain ⟨hM, hz⟩ := fi_mem_N.mp he
  obtain ⟨-, hat, -⟩ := fi_mem_M.mp hM
  have hne := ne_of_mem_activeEdges (fi_M_active hM)
  rw [if_pos hat]
  simp only [sep_w]
  rw [if_pos ((fi_upd z hne hat).mpr hz)]

/-! ## Charging penalties to colors -/

/-- **Charging.**  Each non-hard edge at `v` charges its penalty to at most one color, so by
(eq:room) the penalties of any set of colors sum to at most `ℓ_v - d_F(v) + θ d_F(v)`. -/
theorem fi_sum_pen_le (s : Estimator.Setup) (hvalid : s.g.valid) (hη0 : 0 < s.η)
    (hη1 : s.η < 1) (U : Finset (Fin s.g.n)) (v : Fin s.g.n) (z : Fin s.g.n → ℕ)
    (A : Finset ℕ) :
    ∑ c ∈ A, ∑ e ∈ fi_N s U v z c, (1 - s.target e.1 e.2)
      ≤ ((s.g.L v).card : ℚ) - (hardDeg s v : ℚ) + s.θ * (hardDeg s v : ℚ) := by
  -- the sets `N_c` are the fibres of `e ↦ z (other e)` on `M`
  have h1 : ∑ c ∈ A, ∑ e ∈ fi_N s U v z c, (1 - s.target e.1 e.2)
      ≤ ∑ e ∈ fi_M s U v, (1 - s.target e.1 e.2) := by
    have hrw : ∀ c ∈ A, ∑ e ∈ fi_N s U v z c, (1 - s.target e.1 e.2)
        = ∑ e ∈ fi_M s U v,
            (if z (fi_other v e) = c then (1 - s.target e.1 e.2) else 0) := by
      intro c _
      unfold fi_N
      rw [Finset.sum_filter]
    rw [Finset.sum_congr rfl hrw, Finset.sum_comm]
    refine Finset.sum_le_sum (fun e he => ?_)
    rw [Finset.sum_ite_eq]
    have := (fi_beta_le_target s hvalid (fi_M_active he)).2
    split_ifs
    · exact le_rfl
    · linarith
  -- `target ≥ β`
  have h2 : ∑ e ∈ fi_M s U v, (1 - s.target e.1 e.2)
      ≤ ∑ e ∈ fi_M s U v, (1 - s.g.β e.1 e.2) := by
    refine Finset.sum_le_sum (fun e he => ?_)
    have := (fi_beta_le_target s hvalid (fi_M_active he)).1
    linarith
  -- reindex by the other endpoint
  have h3 : ∑ e ∈ fi_M s U v, (1 - s.g.β e.1 e.2)
      = ∑ e ∈ fi_M s U v, (1 - s.g.β v (fi_other v e)) := by
    refine Finset.sum_congr rfl (fun e he => ?_)
    obtain ⟨-, hat, -⟩ := fi_mem_M.mp he
    unfold fi_other
    by_cases h1 : e.1 = v
    · rw [if_pos h1, h1]
    · rw [if_neg h1]
      have h2 : e.2 = v := hat.resolve_left h1
      have hsym := (hvalid.1 e.1 e.2 (adj_of_mem_activeEdges (fi_M_active he))).1
      rw [hsym, h2]
  have hinj : Set.InjOn (fi_other v) (fi_M s U v : Set (Fin s.g.n × Fin s.g.n)) := by
    intro e he e' he' h
    have he0 := Finset.mem_coe.mp he
    have he0' := Finset.mem_coe.mp he'
    obtain ⟨-, hat, -⟩ := fi_mem_M.mp he0
    obtain ⟨-, hat', -⟩ := fi_mem_M.mp he0'
    have hlt : e.1 < e.2 := (Finset.mem_filter.mp (fi_M_active he0)).2.1
    have hlt' : e'.1 < e'.2 := (Finset.mem_filter.mp (fi_M_active he0')).2.1
    unfold fi_other at h
    by_cases h1 : e.1 = v <;> by_cases h1' : e'.1 = v
    · rw [if_pos h1, if_pos h1'] at h
      exact Prod.ext (h1.trans h1'.symm) h
    · rw [if_pos h1, if_neg h1'] at h
      have h2' : e'.2 = v := hat'.resolve_left h1'
      rw [h1] at hlt
      rw [← h, h2'] at hlt'
      exact absurd (lt_trans hlt hlt') (lt_irrefl v)
    · rw [if_neg h1, if_pos h1'] at h
      have h2 : e.2 = v := hat.resolve_left h1
      rw [h1'] at hlt'
      rw [h, h2] at hlt
      exact absurd (lt_trans hlt' hlt) (lt_irrefl v)
    · rw [if_neg h1, if_neg h1'] at h
      have h2 : e.2 = v := hat.resolve_left h1
      have h2' : e'.2 = v := hat'.resolve_left h1'
      exact Prod.ext h (h2.trans h2'.symm)
  have h4 : ∑ e ∈ fi_M s U v, (1 - s.g.β v (fi_other v e))
      = ∑ j ∈ (fi_M s U v).image (fi_other v), (1 - s.g.β v j) :=
    (Finset.sum_image (f := fun j => 1 - s.g.β v j) hinj).symm
  have hsub : (fi_M s U v).image (fi_other v)
      ⊆ (nbr s.g.graph v).filter (fun j => ¬ adjacent s.hardEdges v j) := by
    intro j hj
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hj
    obtain ⟨-, hat, hnh⟩ := fi_mem_M.mp he
    have heA := fi_M_active he
    have hadj := adj_of_mem_activeEdges heA
    have hna := fi_not_adjacent heA hnh
    refine Finset.mem_filter.mpr ⟨?_, ?_⟩
    · unfold nbr
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      unfold fi_other
      by_cases h1 : e.1 = v
      · rw [if_pos h1, ← h1]
        exact hadj
      · rw [if_neg h1, ← hat.resolve_left h1]
        exact hadj.symm
    · unfold fi_other
      by_cases h1 : e.1 = v
      · rw [if_pos h1, ← h1]
        exact hna
      · rw [if_neg h1, ← hat.resolve_left h1]
        exact fun h => hna (Or.symm h)
  have h5 : ∑ j ∈ (fi_M s U v).image (fi_other v), (1 - s.g.β v j)
      ≤ ∑ j ∈ (nbr s.g.graph v).filter (fun j => ¬ adjacent s.hardEdges v j),
          (1 - s.g.β v j) := by
    refine Finset.sum_le_sum_of_subset_of_nonneg hsub (fun j hj _ => ?_)
    have hjn := (Finset.mem_filter.mp hj).1
    unfold nbr at hjn
    have hadj : s.g.graph.Adj v j := (Finset.mem_filter.mp hjn).2
    have := (sb_beta_bounds s hvalid hadj).2
    linarith
  have h6 := room s hvalid hη0 hη1 v
  linarith

/-- At least `ℓ_v - d_F(v)` colors avoid the colors of the `F[U]`-neighbours of `v`. -/
theorem fi_card_le (s : Estimator.Setup) (U : Finset (Fin s.g.n)) (v : Fin s.g.n)
    (z : Fin s.g.n → ℕ) :
    (s.g.L v).card ≤ ((s.g.L v) \ (nbV s.hardEdges U v).image z).card + hardDeg s v := by
  have h1 := Finset.card_le_card_sdiff_add_card (s := s.g.L v)
    (t := (nbV s.hardEdges U v).image z)
  have h2 : ((nbV s.hardEdges U v).image z).card ≤ (nbV s.hardEdges U v).card :=
    Finset.card_image_le
  have h3 : (nbV s.hardEdges U v).card ≤ hardDeg s v := by
    rw [hardDeg_eq]
    apply Finset.card_le_card
    intro j hj
    exact mem_hardNbr.mpr (mem_nbV.mp hj).2.2
  omega

/-! ## The fill -/

/-- **Lemma 11.3, the fill step.**  If some color of `L_v` avoids the colors of the
`F[U]`-neighbours of `v`, one such color keeps the product of the factors at `v` above `θ/2`. -/
theorem fill_half_theta (s : Estimator.Setup) (hvalid : s.g.valid) (hη0 : 0 < s.η)
    (hη1 : s.η < 1) (U : Finset (Fin s.g.n)) {v : Fin s.g.n} (hv : v ∈ U)
    (z : Fin s.g.n → ℕ)
    (hmiss : ∃ c ∈ s.g.L v, c ∉ (nbV s.hardEdges U v).image z) :
    ∃ c ∈ s.g.L v, c ∉ (nbV s.hardEdges U v).image z ∧
      s.θ / 2 ≤ ∏ e ∈ onSet s.g.activeEdges U, if e.1 = v ∨ e.2 = v then
        sep_w s e (Function.update z v c e.1) (Function.update z v c e.2) else 1 := by
  have hθ0 := theta_pos s hη0
  obtain ⟨c0, hc0L, hc0n⟩ := hmiss
  by_cases ht : s.tight v
  · -- tight site: the fill costs nothing
    refine ⟨c0, hc0L, hc0n, ?_⟩
    rw [fi_prod_eq s U v z c0 hc0n,
      Finset.prod_congr rfl (fun e he => fi_target_tight s ht he), Finset.prod_const_one]
    have := theta_lt_one s hη1
    linarith
  · -- `g_v = ℓ_v - d_F(v) ≥ 1` missing colors share penalty at most `g_v + θ d_F(v)`
    set A := (s.g.L v) \ (nbV s.hardEdges U v).image z with hA
    have hAne : A.Nonempty := ⟨c0, Finset.mem_sdiff.mpr ⟨hc0L, hc0n⟩⟩
    have hlt : hardDeg s v + 1 ≤ (s.g.L v).card := by
      rcases lt_or_eq_of_le (hardDeg_le_card s hvalid hη0 hη1 v) with h | h
      · exact h
      · exfalso
        apply ht
        unfold Estimator.Setup.tight
        exact sep_tight_card s v _ h.symm
    have hcard : (s.g.L v).card ≤ A.card + hardDeg s v := fi_card_le s U v z
    have hsum := fi_sum_pen_le s hvalid hη0 hη1 U v z A
    have hbound : ∑ c ∈ A, ∑ e ∈ fi_N s U v z c, (1 - s.target e.1 e.2)
        ≤ ∑ c ∈ A, (1 + s.θ * (hardDeg s v : ℚ)) := by
      rw [Finset.sum_const, nsmul_eq_mul]
      have hl : (hardDeg s v : ℚ) + 1 ≤ ((s.g.L v).card : ℚ) := by exact_mod_cast hlt
      have hc : ((s.g.L v).card : ℚ) ≤ (A.card : ℚ) + (hardDeg s v : ℚ) := by
        exact_mod_cast hcard
      have hd : (0 : ℚ) ≤ (hardDeg s v : ℚ) := by positivity
      have htd : 0 ≤ s.θ * (hardDeg s v : ℚ) := mul_nonneg hθ0.le hd
      nlinarith [mul_nonneg (by linarith : (0 : ℚ) ≤ (A.card : ℚ) - 1) htd]
    obtain ⟨c, hcA, hc⟩ := Finset.exists_le_of_sum_le hAne hbound
    obtain ⟨hcL, hcn⟩ := Finset.mem_sdiff.mp hcA
    refine ⟨c, hcL, hcn, ?_⟩
    rw [fi_prod_eq s U v z c hcn]
    exact half_theta_le_prod (fi_N s U v z c) s.θ (hardDeg s v : ℚ) hθ0
      (theta_room_le_half s hη0 hη1 v) (fun e => s.target e.1 e.2)
      (fun e he => fi_target_bounds s hvalid hη1 he) hc

end Forest.Est
