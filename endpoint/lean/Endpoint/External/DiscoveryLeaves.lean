import Endpoint.External.DiscoveryProcess

/-! # Singleton users near the discovered blocks, `explore:leaves`

With `d_U(s) = |N(s) ∩ I_U|`, `T_i = Σ_{s ∈ H, X_s ∈ p} d_i(s)`,
`V_H = H ∩ (N(R_U) ∪ {s : d_U(s) > a q / 2})` and `H_0` the users in `V_H`:

* `|V_H| / q ≤ (1 + 2 λ_∂ / a) W` and `Σ_{s ∈ H} d_U(s) ≤ λ_∂ q² W` (`explore:leaves`);
* `|H_0| + Σ_{i ∈ U} T_i / q = Σ_{s ∈ H, X_s ∈ p} h_s` with
  `h_s = 1_{s ∈ V_H} + d_U(s)/q ∈ [0, 2]` (proof of Lemma `explore:tail`, Step 3);
* the direct stages close `R_U` under adjacency of core users, so a
  connected set of core users containing `j` lies in `R_U`, and every user
  adjacent to `R_U` lies in `R_U ∪ H_0` (Section 11, the set `B_T`);
* a user of `H \ H_0` has `d_U(s) ≤ a q / 2` and no neighbour in `R_U`
  (Section 11, the set `H_1`).

Here `a` is the reveal floor, written `af`.
-/

open Finset

namespace Endpoint.External.Discovery

open Endpoint.External.Fine Endpoint.Explore

variable {W : Type*} [Fintype W] [DecidableEq W]

namespace Explorer

variable {G : SimpleGraph W} [DecidableRel G.Adj] {q : ℕ} (E : Explorer G q)

/-- `d_U(s) = |N(s) ∩ I_U|`. -/
noncomputable def dU (X : W → ℕ) (j : W) (s : W) : ℕ := degIn G (E.IU X j) s

/-- `T_i = Σ_{s ∈ H : X_s ∈ p} d_i(s)`. -/
noncomputable def T (X : W → ℕ) (i : Fin E.F.N) : ℕ :=
  ∑ s ∈ E.H with E.IsUser X s, E.d i s

/-- `V_H = H ∩ (N(R_U) ∪ {s ∈ H : d_U(s) > a q / 2})`. -/
noncomputable def VH (X : W → ℕ) (j : W) (af : ℝ) : Finset W :=
  E.H.filter fun s => (∃ v ∈ E.RU X j, G.Adj v s) ∨ af * q / 2 < E.dU X j s

/-- `H_0`, the users in `V_H`. -/
noncomputable def H0 (X : W → ℕ) (j : W) (af : ℝ) : Finset W :=
  (E.VH X j af).filter (E.IsUser X)

/-- `h_s = 1_{s ∈ V_H} + d_U(s)/q`. -/
noncomputable def hval (X : W → ℕ) (j : W) (af : ℝ) (s : W) : ℝ :=
  (if s ∈ E.VH X j af then 1 else 0) + (E.dU X j s : ℝ) / q

/-- The last quantity of `eq:good`, `|H_0| + Σ_{i ∈ U} T_i / q`. -/
noncomputable def leafSum (X : W → ℕ) (j : W) (af : ℝ) : ℝ :=
  (E.H0 X j af).card + ∑ i ∈ univ.filter (fun i => Sum.inl i ∈ E.U X j), (E.T X i : ℝ) / q

private lemma degIn_le_degree (Y : Finset W) (v : W) : degIn G Y v ≤ G.degree v := by
  unfold degIn
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  exact card_le_card inter_subset_left

private lemma dU_add_two_le (X : W → ℕ) (j s : W) : E.dU X j s + 2 ≤ q :=
  le_trans (Nat.add_le_add_right (degIn_le_degree _ _) 2) (E.F.degree s)

private lemma degIn_eq_sum (C : Finset W) (v : W) :
    degIn G C v = ∑ x ∈ C, if G.Adj v x then 1 else 0 := by
  unfold degIn
  rw [sum_boole]
  congr 1
  ext x
  simp [SimpleGraph.mem_neighborFinset, and_comm]

private lemma sum_degIn_comm (A B : Finset W) :
    ∑ s ∈ A, degIn G B s = ∑ y ∈ B, degIn G A y := by
  simp_rw [degIn_eq_sum]
  rw [sum_comm]
  refine sum_congr rfl fun y _ => sum_congr rfl fun s _ => ?_
  simp [G.adj_comm]

private lemma lam_pos : 0 < E.lam := by
  unfold lam
  have := E.F.ηpos
  have := E.F.χpos
  positivity

private lemma IU_eq (X : W → ℕ) (j : W) :
    E.IU X j = (univ.filter (fun i => Sum.inl i ∈ E.U X j)).biUnion E.F.Y := by
  ext v
  simp only [IU, mem_biUnion, mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨β, hβ, hv⟩
    cases β with
    | inl i => exact ⟨i, hβ, hv⟩
    | inr w => simp [isl] at hv
  · rintro ⟨i, hi, hv⟩
    exact ⟨Sum.inl i, hi, hv⟩

private lemma dU_eq_sum (X : W → ℕ) (j s : W) :
    E.dU X j s = ∑ i ∈ univ.filter (fun i => Sum.inl i ∈ E.U X j), E.d i s := by
  unfold dU d degIn
  rw [E.IU_eq, inter_biUnion, card_biUnion]
  intro i _ i' _ hii'
  exact Disjoint.mono inter_subset_right inter_subset_right (E.F.disjoint i i' hii')

/-- `explore:leaves`, second inequality: `Σ_{s ∈ H} d_U(s) ≤ λ_∂ q² W`. -/
theorem dU_sum (X : W → ℕ) {j : W} (hj : j ∈ E.core) (hX : E.IsUser X j) :
    (∑ s ∈ E.H, (E.dU X j s : ℝ)) ≤ E.lam * q ^ 2 * E.Wc X j := by
  set I := univ.filter (fun i : Fin E.F.N => Sum.inl i ∈ E.U X j) with hI
  have h1 : ∀ s, (E.dU X j s : ℝ) = ∑ i ∈ I, (E.d i s : ℝ) := fun s => by
    rw [E.dU_eq_sum]; push_cast; rfl
  have h2 : ∀ i, (∑ s ∈ E.H, (E.d i s : ℝ)) ≤ E.lam * q ^ 2 := by
    intro i
    refine le_trans ?_ (E.boundary_lam i)
    have hsub : E.H ⊆ (E.F.Y i)ᶜ := by
      intro s hs
      rw [mem_compl]
      intro hy
      exact disjoint_left.1 (E.F.singles i) hy (mem_sdiff.1 hs).1
    have : ∑ s ∈ E.H, E.d i s ≤ edgesTo G (E.F.Y i) (E.F.Y i)ᶜ := by
      unfold d edgesTo
      rw [sum_degIn_comm]
      exact sum_le_sum fun y _ => card_le_card (inter_subset_inter (subset_refl _) hsub)
    exact_mod_cast this
  have hIcard : I.card ≤ E.Wc X j := by
    refine le_trans ?_ (E.m_le X hj hX).1
    refine card_le_card_of_injOn Sum.inl ?_ ?_
    · intro i hi
      exact (mem_filter.1 hi).2
    · intro i _ i' _ h
      exact Sum.inl_injective h
  have hl := E.lam_pos
  calc ∑ s ∈ E.H, (E.dU X j s : ℝ) = ∑ i ∈ I, ∑ s ∈ E.H, (E.d i s : ℝ) := by
        simp_rw [h1]; exact sum_comm
    _ ≤ ∑ i ∈ I, E.lam * q ^ 2 := sum_le_sum fun i _ => h2 i
    _ = I.card * (E.lam * q ^ 2) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ E.Wc X j * (E.lam * q ^ 2) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hIcard) (by positivity)
    _ = _ := by ring

/-- `explore:leaves`, first inequality: `|V_H| / q ≤ (1 + 2 λ_∂ / a) W`. -/
theorem VH_card (X : W → ℕ) {j : W} (hj : j ∈ E.core) (hX : E.IsUser X j) {af : ℝ}
    (haf : 0 < af) : ((E.VH X j af).card : ℝ) / q ≤ (1 + 2 * E.lam / af) * E.Wc X j := by
  have hlam := E.lam_pos
  rcases Nat.eq_zero_or_pos q with hq | hq
  · simp only [hq, Nat.cast_zero, div_zero]
    positivity
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  set A := E.H.filter (fun s => ∃ v ∈ E.RU X j, G.Adj v s) with hAdef
  set B := E.H.filter (fun s => af * q / 2 < E.dU X j s) with hBdef
  have hsub : E.VH X j af ⊆ A ∪ B := by
    intro s hs
    simp only [VH, mem_filter] at hs
    simp only [A, B, mem_union, mem_filter]
    rcases hs with ⟨hH, h | h⟩
    · exact Or.inl ⟨hH, h⟩
    · exact Or.inr ⟨hH, h⟩
  have hA : A.card ≤ q * E.Wc X j := by
    have : A ⊆ (E.RU X j).biUnion fun v => G.neighborFinset v := by
      intro s hs
      simp only [A, mem_filter] at hs
      obtain ⟨_, v, hv, hvs⟩ := hs
      exact mem_biUnion.2 ⟨v, hv, (G.mem_neighborFinset v s).2 hvs⟩
    calc A.card ≤ ((E.RU X j).biUnion fun v => G.neighborFinset v).card := card_le_card this
      _ ≤ ∑ v ∈ E.RU X j, (G.neighborFinset v).card := card_biUnion_le
      _ ≤ ∑ v ∈ E.RU X j, q := sum_le_sum fun v _ => by
          rw [G.card_neighborFinset_eq_degree]; have := E.F.degree v; omega
      _ = q * E.Wc X j := by rw [sum_const, smul_eq_mul, mul_comm]; rfl
  have hB : (B.card : ℝ) * (af * q / 2) ≤ E.lam * q ^ 2 * E.Wc X j := by
    calc (B.card : ℝ) * (af * q / 2) = ∑ s ∈ B, af * q / 2 := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ s ∈ B, (E.dU X j s : ℝ) := sum_le_sum fun s hs => (mem_filter.1 hs).2.le
      _ ≤ ∑ s ∈ E.H, (E.dU X j s : ℝ) :=
          sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)
      _ ≤ _ := E.dU_sum X hj hX
  have hcard : ((E.VH X j af).card : ℝ) ≤ A.card + B.card := by
    exact_mod_cast (card_le_card hsub).trans (card_union_le _ _)
  have hB' : (B.card : ℝ) ≤ 2 * E.lam * q * E.Wc X j / af := by
    rw [le_div_iff₀ haf]
    have h3 : ((B.card : ℝ) * af) * q ≤ (2 * E.lam * q * E.Wc X j) * q := by nlinarith
    exact le_of_mul_le_mul_right h3 hqR
  have hA' : (A.card : ℝ) ≤ q * E.Wc X j := by exact_mod_cast hA
  rw [div_le_iff₀ hqR]
  calc ((E.VH X j af).card : ℝ) ≤ A.card + B.card := hcard
    _ ≤ q * E.Wc X j + 2 * E.lam * q * E.Wc X j / af := add_le_add hA' hB'
    _ = (1 + 2 * E.lam / af) * E.Wc X j * q := by field_simp

/-- The identity `|H_0| + Σ_{i ∈ U} T_i / q = Σ_{s ∈ H} h_s 1_{X_s ∈ p}`. -/
theorem leafSum_eq (X : W → ℕ) (j : W) (af : ℝ) :
    E.leafSum X j af = ∑ s ∈ E.H with E.IsUser X s, E.hval X j af s := by
  unfold leafSum hval
  rw [sum_add_distrib]
  congr 1
  · rw [sum_boole]
    congr 2
    ext s
    simp only [H0, VH, mem_filter]
    constructor
    · rintro ⟨⟨hH, hP⟩, hU⟩
      exact ⟨⟨hH, hU⟩, hH, hP⟩
    · rintro ⟨⟨hH, hU⟩, _, hP⟩
      exact ⟨⟨hH, hP⟩, hU⟩
  · simp only [T]
    push_cast
    simp_rw [sum_div]
    rw [sum_comm]
    refine sum_congr rfl fun s _ => ?_
    rw [E.dU_eq_sum]
    push_cast
    rw [sum_div]

/-- `0 ≤ h_s ≤ 2`. -/
theorem hval_mem (X : W → ℕ) (j : W) (af : ℝ) (s : W) :
    0 ≤ E.hval X j af s ∧ E.hval X j af s ≤ 2 := by
  unfold hval
  have h1 : (0 : ℝ) ≤ (E.dU X j s : ℝ) / q := by positivity
  have h2 : (E.dU X j s : ℝ) / q ≤ 1 := by
    rcases Nat.eq_zero_or_pos q with hq | hq
    · simp [hq]
    · rw [div_le_one (by exact_mod_cast hq)]
      have := E.dU_add_two_le X j s
      exact_mod_cast (by omega : E.dU X j s ≤ q)
  constructor <;> split_ifs <;> linarith

/-- The direct stages: a core user adjacent to `R_U` belongs to `R_U`. -/
theorem RU_closed (X : W → ℕ) {j : W} (hj : j ∈ E.core) {v w : W} (hv : v ∈ E.RU X j)
    (hvw : G.Adj v w) (hw : w ∈ E.core) (hwX : E.IsUser X w) : w ∈ E.RU X j := by
  obtain ⟨β, hβU, hvβ⟩ := mem_biUnion.1 hv
  have hβf : β ∈ E.found X j := List.mem_toFinset.1 hβU
  have hβc := E.found_core X hj β hβf
  obtain ⟨_, hwb⟩ := E.blk_mem hw
  by_cases hU : E.blk w ∈ E.U X j
  · exact mem_biUnion.2 ⟨E.blk w, hU, mem_filter.2 ⟨hwb, hwX⟩⟩
  · exfalso
    have hσ : Stage.direct ∈ E.stages β := by cases β <;> simp [stages]
    have hfin := E.stage_final X j hβf hσ
    have hneed : E.need β Stage.direct = 1 := by cases β <;> rfl
    rw [hneed, Nat.lt_one_iff, card_eq_zero] at hfin
    have hwβ : w ∉ E.bset β := fun h => hU (by rw [E.blk_eq hβc h]; exact hβU)
    have hmem : w ∈ (E.testSet β (E.usersIn X β) Stage.direct).filter
        fun v => E.blk v ∉ E.U X j ∧ E.IsUser X v := by
      refine mem_filter.2 ⟨?_, hU, hwX⟩
      simp only [testSet, mem_filter]
      exact ⟨hw, hwβ, v, hvβ, hvw⟩
    rw [hfin] at hmem
    simp at hmem

/-- Following any path of core users from `j` discovers each successive block. -/
theorem connected_RU (X : W → ℕ) {j : W} (hj : j ∈ E.core) (hX : E.IsUser X j)
    (T : Finset W) (hjT : j ∈ T) (hT : T ⊆ E.core) (hTX : ∀ v ∈ T, E.IsUser X v)
    (hconn : (G.induce (T : Set W)).Connected) : T ⊆ E.RU X j := by
  have hj' : j ∈ E.RU X j := by
    refine mem_biUnion.2 ⟨E.blk j, ?_, mem_filter.2 ⟨(E.blk_mem hj).2, hX⟩⟩
    rw [U, List.mem_toFinset, found_eq]
    exact List.mem_cons_self
  intro t ht
  obtain ⟨p⟩ := hconn.preconnected ⟨j, hjT⟩ ⟨t, ht⟩
  suffices H : ∀ (x y : (T : Set W)) (_ : (G.induce (T : Set W)).Walk x y),
      x.1 ∈ E.RU X j → y.1 ∈ E.RU X j from H _ _ p hj'
  intro x y p
  induction p with
  | nil => exact id
  | cons h _ ih =>
    intro hx
    exact ih (E.RU_closed X hj hx h (hT (Subtype.prop _)) (hTX _ (Subtype.prop _)))

/-- Every user adjacent to `R_U` belongs to `R_U ∪ H_0` (the set `B_T` of Section 11). -/
theorem boundary_users (X : W → ℕ) {j : W} (hj : j ∈ E.core) (af : ℝ) {v w : W}
    (hv : v ∈ E.RU X j) (hvw : G.Adj v w) (hwX : E.IsUser X w) :
    w ∈ E.RU X j ∨ w ∈ E.H0 X j af := by
  by_cases hw : w ∈ E.core
  · exact Or.inl (E.RU_closed X hj hv hvw hw hwX)
  · right
    have hwH : w ∈ E.H := by simpa [core] using hw
    simp only [H0, VH, mem_filter]
    exact ⟨⟨hwH, Or.inl ⟨v, hv, hvw⟩⟩, hwX⟩

/-- A user of `H` outside `H_0` has `d_U(s) ≤ a q / 2` and no neighbour in `R_U`
(the set `H_1` of Section 11). -/
theorem outside_H0 (X : W → ℕ) (j : W) (af : ℝ) {s : W} (hs : s ∈ E.H) (hsX : E.IsUser X s)
    (h0 : s ∉ E.H0 X j af) :
    (E.dU X j s : ℝ) ≤ af * q / 2 ∧ ∀ v ∈ E.RU X j, ¬ G.Adj v s := by
  have hVH : s ∉ E.VH X j af := fun h => h0 (mem_filter.2 ⟨h, hsX⟩)
  refine ⟨not_lt.1 fun h => hVH (mem_filter.2 ⟨hs, Or.inr h⟩), ?_⟩
  intro v hv hvs
  exact hVH (mem_filter.2 ⟨hs, Or.inl ⟨v, hv, hvs⟩⟩)

end Explorer

end Endpoint.External.Discovery
