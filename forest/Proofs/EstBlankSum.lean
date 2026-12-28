import Proofs.EstSeparate

set_option autoImplicit false
noncomputable section
open scoped Classical
namespace Forest.Est
open Forest Forest.Estimator

/-!
# Est: the blank decomposition of the remainder (Lemma 11.3, `count:weighted`)

On the colourable remainder `R` every site may also take its private blank
`blank i`, with activity `λ = blankWeight`.  Since blanks are distinct and never
equal a public colour, an edge touching a blank carries the factor `1`, so
grouping the assignments by their blank set `B` gives
`Z_{R,λ} = ∑_{B ⊆ R} λ^{|B|} Z(R - B)`.  The empty set gives `Z_R ≤ Z_{R,λ}`;
iterating a vertex-deletion bound `Z(U - r) ≤ K Z(U)` gives
`Z_{R,λ} ≤ (1 + λ K)^{|R|} Z_R`.
-/

/-! ## The blank-augmented partition function -/

/-- The partial partition function with private blanks of activity
`λ = s.blankWeight` on the remainder. -/
def blankZ (s : Estimator.Setup) : ℚ :=
  ∑ x ∈ Fintype.piFinset (fun i => if i ∈ s.remainder then insert (s.blank i) (s.g.L i)
      else ({0} : Finset ℕ)),
    s.blankWeight ^ (s.remainder.filter (fun i => x i = s.blank i)).card *
      ∏ e ∈ onSet s.g.activeEdges s.remainder, sep_w s e (x e.1) (x e.2)

/-! ## Blanks are private labels -/

/-- No blank is a public colour of any site. -/
theorem blank_notMem_L' (s : Estimator.Setup) (i j : Fin s.g.n) : s.blank i ∉ s.g.L j := by
  intro h
  have h1 : s.blank i ∈ s.names := by
    unfold Estimator.Setup.names
    exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, h⟩
  have h2 : s.blank i ≤ s.names.sup id := Finset.le_sup (f := id) h1
  have h3 : s.blank i = s.names.sup id + 1 + i.val := rfl
  omega

/-- The blank of a site is not one of its colours. -/
theorem blank_notMem_L (s : Estimator.Setup) (i : Fin s.g.n) : s.blank i ∉ s.g.L i :=
  blank_notMem_L' s i i

/-- Distinct sites have distinct blanks. -/
theorem blank_injective (s : Estimator.Setup) : Function.Injective s.blank := by
  intro i j h
  have hi : s.blank i = s.names.sup id + 1 + i.val := rfl
  have hj : s.blank j = s.names.sup id + 1 + j.val := rfl
  exact Fin.ext (by omega)

/-! ## Notation for the proof -/

/-- The blank set of an assignment. -/
def bs_bset (s : Estimator.Setup) (x : Fin s.g.n → ℕ) : Finset (Fin s.g.n) :=
  s.remainder.filter (fun i => x i = s.blank i)

/-- The assignments summed over in `blankZ`. -/
def bs_dom (s : Estimator.Setup) : Finset (Fin s.g.n → ℕ) :=
  Fintype.piFinset (fun i => if i ∈ s.remainder then insert (s.blank i) (s.g.L i)
      else ({0} : Finset ℕ))

theorem bs_mem_bset {s : Estimator.Setup} {x : Fin s.g.n → ℕ} {i : Fin s.g.n} :
    i ∈ bs_bset s x ↔ i ∈ s.remainder ∧ x i = s.blank i :=
  Finset.mem_filter

theorem bs_dom_R {s : Estimator.Setup} {x : Fin s.g.n → ℕ} (hx : x ∈ bs_dom s) {i : Fin s.g.n}
    (hi : i ∈ s.remainder) : x i = s.blank i ∨ x i ∈ s.g.L i := by
  have h := Fintype.mem_piFinset.mp hx i
  rw [if_pos hi] at h
  exact Finset.mem_insert.mp h

theorem bs_dom_notR {s : Estimator.Setup} {x : Fin s.g.n → ℕ} (hx : x ∈ bs_dom s)
    {i : Fin s.g.n} (hi : i ∉ s.remainder) : x i = 0 := by
  have h := Fintype.mem_piFinset.mp hx i
  rw [if_neg hi] at h
  exact Finset.mem_singleton.mp h

/-- A site carrying its blank disagrees with every other site of the remainder. -/
theorem bs_ne_of_blank {s : Estimator.Setup} {x : Fin s.g.n → ℕ} (hx : x ∈ bs_dom s)
    {a b : Fin s.g.n} (hab : a ≠ b) (ha : x a = s.blank a) (hb : b ∈ s.remainder) :
    x b ≠ x a := by
  rw [ha]
  rcases bs_dom_R hx hb with h | h
  · rw [h]
    exact fun h' => hab (blank_injective s h').symm
  · intro h'
    rw [h'] at h
    exact blank_notMem_L' s a b h

/-! ## One fibre: the assignments with a prescribed blank set -/

/-- The assignments with blank set exactly `B ⊆ R` contribute the partition
function of `R - B`. -/
theorem bs_fiber (s : Estimator.Setup) {B : Finset (Fin s.g.n)} (hB : B ⊆ s.remainder) :
    ∑ x ∈ (bs_dom s).filter (fun x => bs_bset s x = B),
        ∏ e ∈ onSet s.g.activeEdges s.remainder, sep_w s e (x e.1) (x e.2)
      = pfOn s.g.L s.g.activeEdges (sep_w s) (s.remainder \ B) := by
  unfold pfOn
  refine Finset.sum_nbij' (fun x i => if i ∈ s.remainder \ B then x i else 0)
    (fun y i => if i ∈ B then s.blank i else y i) ?_ ?_ ?_ ?_ ?_
  · -- the forward map lands in the assignments of `R - B`
    intro x hx
    obtain ⟨hxD, hxB⟩ := Finset.mem_filter.mp hx
    refine Fintype.mem_piFinset.mpr fun i => ?_
    by_cases hi : i ∈ s.remainder \ B
    · rw [if_pos hi, if_pos hi]
      obtain ⟨hiR, hiB⟩ := Finset.mem_sdiff.mp hi
      rcases bs_dom_R hxD hiR with h | h
      · exact absurd (hxB ▸ bs_mem_bset.mpr ⟨hiR, h⟩) hiB
      · exact h
    · rw [if_neg hi, if_neg hi]
      exact Finset.mem_singleton_self 0
  · -- the backward map lands in the fibre over `B`
    intro y hy
    have hy' := Fintype.mem_piFinset.mp hy
    refine Finset.mem_filter.mpr ⟨?_, ?_⟩
    · refine Fintype.mem_piFinset.mpr fun i => ?_
      by_cases hiB : i ∈ B
      · rw [if_pos (hB hiB), if_pos hiB]
        exact Finset.mem_insert_self _ _
      · rw [if_neg hiB]
        by_cases hiR : i ∈ s.remainder
        · have h2 := hy' i
          rw [if_pos (Finset.mem_sdiff.mpr ⟨hiR, hiB⟩)] at h2
          rw [if_pos hiR]
          exact Finset.mem_insert_of_mem h2
        · have h2 := hy' i
          have hni : i ∉ s.remainder \ B := fun h => hiR (Finset.mem_sdiff.mp h).1
          rw [if_neg hni] at h2
          rw [if_neg hiR]
          exact h2
    · ext i
      rw [bs_mem_bset]
      constructor
      · rintro ⟨hiR, hi⟩
        by_contra hiB
        have h1 : (if i ∈ B then s.blank i else y i) = y i := if_neg hiB
        have h2 := hy' i
        rw [if_pos (Finset.mem_sdiff.mpr ⟨hiR, hiB⟩)] at h2
        have h3 : y i = s.blank i := h1.symm.trans hi
        rw [h3] at h2
        exact blank_notMem_L s i h2
      · intro hiB
        exact ⟨hB hiB, if_pos hiB⟩
  · -- backward after forward is the identity on the fibre
    intro x hx
    obtain ⟨hxD, hxB⟩ := Finset.mem_filter.mp hx
    funext i
    dsimp only
    by_cases hiB : i ∈ B
    · rw [if_pos hiB]
      have hmem : i ∈ bs_bset s x := by rw [hxB]; exact hiB
      exact (bs_mem_bset.mp hmem).2.symm
    · rw [if_neg hiB]
      by_cases hiR : i ∈ s.remainder
      · rw [if_pos (Finset.mem_sdiff.mpr ⟨hiR, hiB⟩)]
      · have hni : i ∉ s.remainder \ B := fun h => hiR (Finset.mem_sdiff.mp h).1
        rw [if_neg hni]
        exact (bs_dom_notR hxD hiR).symm
  · -- forward after backward is the identity on the assignments of `R - B`
    intro y hy
    funext i
    dsimp only
    by_cases hi : i ∈ s.remainder \ B
    · rw [if_pos hi, if_neg (Finset.mem_sdiff.mp hi).2]
    · rw [if_neg hi]
      have h2 := Fintype.mem_piFinset.mp hy i
      rw [if_neg hi] at h2
      exact (Finset.mem_singleton.mp h2).symm
  · -- the weight is preserved: edges touching a blank carry the factor `1`
    intro x hx
    obtain ⟨hxD, hxB⟩ := Finset.mem_filter.mp hx
    have hsub : onSet s.g.activeEdges (s.remainder \ B) ⊆ onSet s.g.activeEdges s.remainder :=
      pf_onSet_subset _ Finset.sdiff_subset
    refine (Finset.prod_subset hsub ?_).symm.trans ?_
    · intro e he hne
      obtain ⟨heE, h1, h2⟩ := (pf_mem_onSet _ _ e).mp he
      have hne' : e.1 ≠ e.2 := ne_of_mem_activeEdges heE
      have hB12 : e.1 ∈ B ∨ e.2 ∈ B := by
        by_contra hcon
        rw [not_or] at hcon
        exact hne ((pf_mem_onSet _ _ e).mpr ⟨heE, Finset.mem_sdiff.mpr ⟨h1, hcon.1⟩,
          Finset.mem_sdiff.mpr ⟨h2, hcon.2⟩⟩)
      have hneq : x e.1 ≠ x e.2 := by
        rcases hB12 with hb | hb
        · have hmem : e.1 ∈ bs_bset s x := by rw [hxB]; exact hb
          exact (bs_ne_of_blank hxD hne' (bs_mem_bset.mp hmem).2 h2).symm
        · have hmem : e.2 ∈ bs_bset s x := by rw [hxB]; exact hb
          exact bs_ne_of_blank hxD hne'.symm (bs_mem_bset.mp hmem).2 h1
      show (if x e.1 = x e.2 then s.target e.1 e.2 else 1) = 1
      rw [if_neg hneq]
    · refine Finset.prod_congr rfl fun e he => ?_
      obtain ⟨-, h1, h2⟩ := (pf_mem_onSet _ _ e).mp he
      dsimp only
      rw [if_pos h1, if_pos h2]

/-! ## The blank decomposition -/

/-- **The blank decomposition** `Z_{R,λ} = ∑_{B ⊆ R} λ^{|B|} Z(R - B)`. -/
theorem blankZ_eq_sum (s : Estimator.Setup) :
    blankZ s = ∑ B ∈ s.remainder.powerset,
      s.blankWeight ^ B.card * pfOn s.g.L s.g.activeEdges (sep_w s) (s.remainder \ B) := by
  have hmaps : ∀ x ∈ bs_dom s, bs_bset s x ∈ s.remainder.powerset :=
    fun x _ => Finset.mem_powerset.mpr (Finset.filter_subset _ _)
  have h1 : blankZ s = ∑ x ∈ bs_dom s, s.blankWeight ^ (bs_bset s x).card *
      ∏ e ∈ onSet s.g.activeEdges s.remainder, sep_w s e (x e.1) (x e.2) := rfl
  rw [h1, ← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun B hB => ?_
  rw [← bs_fiber s (Finset.mem_powerset.mp hB), Finset.mul_sum]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [(Finset.mem_filter.mp hx).2]

/-! ## Nonnegativity -/

/-- The blank activity is nonnegative (it is a square over a positive number). -/
theorem bs_blankWeight_nonneg (s : Estimator.Setup) : 0 ≤ s.blankWeight := by
  unfold Estimator.Setup.blankWeight Estimator.Setup.θ
  have h : s.η * (s.η / (64 * ((s.g.n : ℚ) + 1) * (s.g.activeEdges.card + 1 : ℚ)))
      = s.η ^ 2 / (64 * ((s.g.n : ℚ) + 1) * (s.g.activeEdges.card + 1 : ℚ)) := by ring
  rw [h]
  positivity

/-- The modified factors are nonnegative on the active edges. -/
theorem bs_sep_w_nonneg (s : Estimator.Setup) (hvalid : s.g.valid) (V : Finset (Fin s.g.n))
    {e : Fin s.g.n × Fin s.g.n} (he : e ∈ onSet s.g.activeEdges V) (a b : ℕ) :
    0 ≤ sep_w s e a b := by
  show 0 ≤ (if a = b then s.target e.1 e.2 else 1)
  by_cases hab : a = b
  · rw [if_pos hab]
    exact target_nonneg s hvalid.1 (adj_of_mem_activeEdges ((pf_mem_onSet _ _ e).mp he).1)
  · rw [if_neg hab]
    exact zero_le_one

theorem bs_pfOn_nonneg (s : Estimator.Setup) (hvalid : s.g.valid) (V : Finset (Fin s.g.n)) :
    0 ≤ pfOn s.g.L s.g.activeEdges (sep_w s) V := by
  unfold pfOn
  exact Finset.sum_nonneg fun x _ =>
    Finset.prod_nonneg fun e he => bs_sep_w_nonneg s hvalid V he _ _

/-! ## The two bounds -/

/-- **Lower bound**: the empty blank set gives `Z_R ≤ Z_{R,λ}`. -/
theorem pfOn_le_blankZ (s : Estimator.Setup) (hvalid : s.g.valid) :
    pfOn s.g.L s.g.activeEdges (sep_w s) s.remainder ≤ blankZ s := by
  rw [blankZ_eq_sum]
  have h0 : (∅ : Finset (Fin s.g.n)) ∈ s.remainder.powerset := Finset.empty_mem_powerset _
  refine le_trans ?_ (Finset.single_le_sum
    (f := fun B => s.blankWeight ^ B.card * pfOn s.g.L s.g.activeEdges (sep_w s) (s.remainder \ B))
    (fun B _ => mul_nonneg (pow_nonneg (bs_blankWeight_nonneg s) _) (bs_pfOn_nonneg s hvalid _))
    h0)
  simp only [Finset.card_empty, pow_zero, one_mul, Finset.sdiff_empty, le_refl]

/-- Iterated vertex deletion: `Z(R - B) ≤ K^{|B|} Z(R)` for `B ⊆ R`. -/
theorem bs_delete_iter (s : Estimator.Setup) (K : ℚ) (hK : 0 ≤ K)
    (hdel : ∀ U ⊆ s.remainder, ∀ r ∈ U,
      pfOn s.g.L s.g.activeEdges (sep_w s) (U.erase r)
        ≤ K * pfOn s.g.L s.g.activeEdges (sep_w s) U) :
    ∀ B : Finset (Fin s.g.n), B ⊆ s.remainder →
      pfOn s.g.L s.g.activeEdges (sep_w s) (s.remainder \ B)
        ≤ K ^ B.card * pfOn s.g.L s.g.activeEdges (sep_w s) s.remainder := by
  intro B
  induction B using Finset.induction_on with
  | empty =>
    intro _
    simp only [Finset.sdiff_empty, Finset.card_empty, pow_zero, one_mul, le_refl]
  | insert b B hb ih =>
    intro hsub
    have hBR : B ⊆ s.remainder := (Finset.subset_insert b B).trans hsub
    have hbR : b ∈ s.remainder := hsub (Finset.mem_insert_self b B)
    have hU : s.remainder \ B ⊆ s.remainder := Finset.sdiff_subset
    have hr : b ∈ s.remainder \ B := Finset.mem_sdiff.mpr ⟨hbR, hb⟩
    rw [Finset.sdiff_insert, Finset.card_insert_of_notMem hb]
    calc pfOn s.g.L s.g.activeEdges (sep_w s) ((s.remainder \ B).erase b)
        ≤ K * pfOn s.g.L s.g.activeEdges (sep_w s) (s.remainder \ B) := hdel _ hU b hr
      _ ≤ K * (K ^ B.card * pfOn s.g.L s.g.activeEdges (sep_w s) s.remainder) :=
          mul_le_mul_of_nonneg_left (ih hBR) hK
      _ = K ^ (B.card + 1) * pfOn s.g.L s.g.activeEdges (sep_w s) s.remainder := by ring

/-- **Upper bound**: a vertex-deletion bound `Z(U - r) ≤ K Z(U)` on the remainder
gives `Z_{R,λ} ≤ (1 + λ K)^{|R|} Z_R`. -/
theorem blankZ_le_of_delete (s : Estimator.Setup) (K : ℚ) (hK : 0 ≤ K)
    (hdel : ∀ U ⊆ s.remainder, ∀ r ∈ U,
      pfOn s.g.L s.g.activeEdges (sep_w s) (U.erase r)
        ≤ K * pfOn s.g.L s.g.activeEdges (sep_w s) U) :
    blankZ s ≤ (1 + s.blankWeight * K) ^ s.remainder.card
                 * pfOn s.g.L s.g.activeEdges (sep_w s) s.remainder := by
  rw [blankZ_eq_sum]
  have hl := bs_blankWeight_nonneg s
  calc ∑ B ∈ s.remainder.powerset,
        s.blankWeight ^ B.card * pfOn s.g.L s.g.activeEdges (sep_w s) (s.remainder \ B)
      ≤ ∑ B ∈ s.remainder.powerset, s.blankWeight ^ B.card *
          (K ^ B.card * pfOn s.g.L s.g.activeEdges (sep_w s) s.remainder) :=
        Finset.sum_le_sum fun B hB => mul_le_mul_of_nonneg_left
          (bs_delete_iter s K hK hdel B (Finset.mem_powerset.mp hB)) (pow_nonneg hl _)
    _ = (∑ B ∈ s.remainder.powerset, (s.blankWeight * K) ^ B.card
            * 1 ^ (s.remainder.card - B.card))
          * pfOn s.g.L s.g.activeEdges (sep_w s) s.remainder := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun B _ => ?_
        rw [one_pow, mul_one, mul_pow]
        ring
    _ = (1 + s.blankWeight * K) ^ s.remainder.card
          * pfOn s.g.L s.g.activeEdges (sep_w s) s.remainder := by
        rw [Finset.sum_pow_mul_eq_add_pow, add_comm]

/-! ## The exponential bound -/

/-- `(1 + a)^k ≤ exp (a k)` for `a ≥ 0`. -/
theorem one_add_pow_le_exp (a : ℝ) (ha : 0 ≤ a) (k : ℕ) : (1 + a) ^ k ≤ Real.exp (a * k) := by
  have h1 : 1 + a ≤ Real.exp a := by
    have := Real.add_one_le_exp a
    linarith
  calc (1 + a) ^ k ≤ Real.exp a ^ k := pow_le_pow_left₀ (by linarith) h1 k
    _ = Real.exp (a * k) := by rw [← Real.exp_nat_mul, mul_comm]

end Forest.Est
