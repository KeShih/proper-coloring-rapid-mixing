import ColoringTriangleFree.DeletionTree
import ColoringFiveQuarters.Consequences
import ColoringFiveQuarters.Padding

/-!
# Semantic bridges and restatements

* `hcMarg_eq_xiVal`: the node weight `p(ω) = xiVal F S λ v` used in Lemmas H2/H3 is the
  occupation probability `ν(v ∈ I)` (`hcMarg`) of the hard-core measure on the induced graph.
* `lemma_C1`: Lemma C1 of the spine (single-colour star operators and two-site bounds), i.e.
  Lemma 4.1 of the 5/4 paper for surplus `s₀ ≥ 3`, collected from
  `ColoringFiveQuarters.StarOperators`.
* `l2_to_tv`: the `L²`-to-TV bound `TV ≤ (1/2) e^{-γ t} (∏_v |L_v|)^{1/2}`.
-/

set_option linter.unusedSectionVars false

open scoped BigOperators
open Finset
open ColoringFiveQuarters

namespace ColoringTriangleFree

section OccupationProbability

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Sums over independent sets of the induced graph `F[U]` (as subsets of the subtype) agree with
sums over independent subsets of `U`. -/
lemma sum_indepSets_eq_sum_indepSub (F : SimpleGraph V) [DecidableRel F.Adj] (U : Finset V)
    (lam : {u // u ∈ U} → ℝ)
    (P : Finset {x // x ∈ U} → Prop) [DecidablePred P]
    (Q : Finset V → Prop) [DecidablePred Q]
    (hPQ : ∀ I : Finset {x // x ∈ U}, P I ↔ Q (I.map ⟨Subtype.val, Subtype.val_injective⟩)) :
    ∑ I ∈ indepSets (F.induce (U : Set V)), (if P I then hcWeight lam I else 0) =
      ∑ J ∈ (indepSub F U).filter Q, ∏ w ∈ J, extAct U lam w := by
  let H := F.induce (U : Set V)
  let emb : {x // x ∈ U} ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
  rw [← Finset.sum_filter]
  refine Finset.sum_bij (fun I _ => I.map emb) ?_ ?_ ?_ ?_
  · intro I hI
    simp only [Finset.mem_filter, indepSets, Finset.mem_univ, true_and, mem_indepSub] at hI ⊢
    refine ⟨⟨fun x hx => ?_, fun a ha b hb => ?_⟩, (hPQ I).mp hI.2⟩
    · rcases Finset.mem_map.mp hx with ⟨y, _, rfl⟩; exact y.2
    · rcases Finset.mem_map.mp ha with ⟨a', ha', rfl⟩
      rcases Finset.mem_map.mp hb with ⟨b', hb', rfl⟩
      exact hI.1 a' ha' b' hb'
  · intro I₁ _ I₂ _ h
    exact Finset.map_injective emb h
  · intro J hJ
    simp only [Finset.mem_filter, mem_indepSub] at hJ
    let embJ : {x // x ∈ J} ↪ {x // x ∈ U} :=
      ⟨fun x => ⟨x.1, hJ.1.1 x.2⟩, fun a b h =>
        Subtype.ext (congrArg (fun y : {x // x ∈ U} => y.1) h)⟩
    let I : Finset {x // x ∈ U} := J.attach.map embJ
    have hImap : I.map emb = J := by
      ext x
      simp only [I, embJ, emb, Finset.mem_map, Finset.mem_attach, true_and,
        Function.Embedding.coeFn_mk]
      constructor
      · rintro ⟨_, ⟨⟨a, ha⟩, rfl⟩, rfl⟩; exact ha
      · intro hx; exact ⟨⟨x, hJ.1.1 hx⟩, ⟨⟨x, hx⟩, rfl⟩, rfl⟩
    refine ⟨I, ?_, hImap⟩
    simp only [Finset.mem_filter, indepSets, Finset.mem_univ, true_and]
    refine ⟨fun a ha b hb => ?_, (hPQ I).mpr (hImap.symm ▸ hJ.2)⟩
    have haJ : a.1 ∈ J := hImap ▸ Finset.mem_map_of_mem emb ha
    have hbJ : b.1 ∈ J := hImap ▸ Finset.mem_map_of_mem emb hb
    exact hJ.1.2 a.1 haJ b.1 hbJ
  · intro I _
    unfold hcWeight
    rw [Finset.prod_map]
    refine Finset.prod_congr rfl fun x _ => ?_
    simp [extAct, emb, x.2]
/-- `xiVal` is the occupation probability in subset form: `Z(v ∈ I)/Z`. -/
lemma xiVal_eq_div (F : SimpleGraph V) [DecidableRel F.Adj] {S : Finset V} {lam : V → ℝ}
    (hlam : ∀ w ∈ S, 0 < lam w) {v : V} (hv : v ∈ S) :
    xiVal F S lam v = subZIn F S lam v / subZ F S lam := by
  unfold xiVal occOdds
  have hOut := subZOut_pos F hlam v
  have hIn := subZIn_pos F hlam hv
  rw [subZ_eq_add F S lam v]
  field_simp
  ring

/-- **The node weight `p(ω)` is the occupation probability.**  For positive activities on `U`,
`xiVal F U (extAct U lam) r` equals `ν(r ∈ I) = hcMarg (F.induce U) lam r`. -/
theorem hcMarg_eq_xiVal (F : SimpleGraph V) [DecidableRel F.Adj] (U : Finset V)
    (lam : {u // u ∈ U} → ℝ) (hlam : ∀ u, 0 < lam u) (r : {u // u ∈ U}) :
    hcMarg (F.induce (U : Set V)) lam r = xiVal F U (extAct U lam) r.1 := by
  have hlamExt : ∀ w ∈ U, 0 < extAct U lam w := by
    intro w hw
    simp only [extAct, dif_pos hw]
    exact hlam ⟨w, hw⟩
  rw [xiVal_eq_div F hlamExt r.2]
  have hZ : hcZ (F.induce (U : Set V)) lam = subZ F U (extAct U lam) := by
    have h := sum_indepSets_eq_sum_indepSub F U lam (fun _ => True) (fun _ => True)
      (fun _ => Iff.rfl)
    simpa [hcZ, subZ] using h
  have hIn : ∑ I ∈ indepSets (F.induce (U : Set V)), (if r ∈ I then hcWeight lam I else 0) =
      subZIn F U (extAct U lam) r.1 := by
    unfold subZIn
    refine sum_indepSets_eq_sum_indepSub F U lam (fun I => r ∈ I) (fun J => r.1 ∈ J) ?_
    intro I
    simp only [Finset.mem_map, Function.Embedding.coeFn_mk]
    exact ⟨fun hx => ⟨r, hx, rfl⟩, fun ⟨y, hy, h⟩ => Subtype.ext h ▸ hy⟩
  rw [← hZ, ← hIn]
  unfold hcMarg hcE hcProb
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun I _ => ?_
  by_cases h : r ∈ I
  · simp [h]
  · simp [h]

end OccupationProbability

section LemmaC1

variable {V C : Type*} [Fintype V] [DecidableEq V] [DecidableEq C]

/-- **Lemma C1 (star operators, two-site bounds)**: Lemma 4.1 of the 5/4 paper for surplus
`s₀ ≥ 3` (collected from `ColoringFiveQuarters.StarOperators`).  With `D = ⟨f, L f⟩`:

1. `∑_c L_c = 2L`, `⟨f, L_c g⟩ = M_c(f, g) + V_c(f, g)`,
   `∑_c M_c(f) = ∑_v E[(Q_v f)²/(1 - p_v)] ≥ D`, `∑_c V_c(f) ≤ D`;
2. `∑_c ‖L_c f‖² ≤ (1 + 2/s₀) ‖L f‖² + (50Δ/(9 s₀²)) D`;
3. `Θ(f) ≤ 16 ‖L f‖² + (38Δ/s₀) D`;
4. `∑_{u ~ v} ‖Q_u Q_v f‖² ≤ (1/2) Θ(f) + (8Δ/s₀) D` (ordered edges). -/
theorem lemma_C1 (F : SimpleGraph V) [DecidableRel F.Adj] (L : V → Finset C)
    (Δ : ℕ) (s₀ : ℝ) (hdeg : ∀ v, F.degree v ≤ Δ) (hs0 : 3 ≤ s₀)
    (hL : ∀ v, (F.degree v : ℝ) + s₀ ≤ (L v).card) (f g : (V → C) → ℝ) :
    (∀ σ ∈ Ω F L, ∑ c ∈ colorUniv L, Lc F L c f σ = 2 * Lop F L f σ) ∧
    (∀ c : C, finInner (Ω F L) f (Lc F L c g) = Mc F L c f g + Vc F L c f g) ∧
    (∑ c ∈ colorUniv L, Mc F L c f f =
      ∑ v : V, finE (Ω F L) (fun σ => (Qv F L v f σ) ^ 2 / (1 - pInv F L σ v))) ∧
    (finInner (Ω F L) f (Lop F L f) ≤ ∑ c ∈ colorUniv L, Mc F L c f f) ∧
    (∑ c ∈ colorUniv L, Vc F L c f f ≤ finInner (Ω F L) f (Lop F L f)) ∧
    (∑ c ∈ colorUniv L, finNormSq (Ω F L) (Lc F L c f) ≤
      (1 + 2 / s₀) * finNormSq (Ω F L) (Lop F L f) +
        (50 * (Δ : ℝ) / (9 * s₀ ^ 2)) * finInner (Ω F L) f (Lop F L f)) ∧
    (Theta F L f ≤ 16 * finNormSq (Ω F L) (Lop F L f) +
      (38 * (Δ : ℝ) / s₀) * finInner (Ω F L) f (Lop F L f)) ∧
    (∑ u : V, ∑ v ∈ F.neighborFinset u, finNormSq (Ω F L) (Qv F L u (Qv F L v f)) ≤
      (1 / 2) * Theta F L f + (8 * (Δ : ℝ) / s₀) * finInner (Ω F L) f (Lop F L f)) :=
  ⟨sum_Lc_eq_two_Lop F L f, fun c => finInner_Lc_eq_Mc_add_Vc F L c f g, sum_Mc_eq F L f,
    sum_Mc_ge_D F L f, sum_Vc_le_D F L f, sum_Lc_normSq_le F L Δ s₀ hdeg hs0 hL f,
    Theta_le F L Δ s₀ hdeg hs0 hL f, sum_adj_QuQv_le F L Δ s₀ hdeg hs0 hL f⟩

end LemmaC1

section L2TV

variable {V C : Type*} [Fintype V] [DecidableEq V] [DecidableEq C]

lemma Ω_card_le_prod (G : SimpleGraph V) [DecidableRel G.Adj] (L : V → Finset C) :
    (Ω G L).card ≤ ∏ v : V, (L v).card := by
  unfold Ω
  calc ((Fintype.piFinset L).filter _).card ≤ (Fintype.piFinset L).card := Finset.card_filter_le _ _
    _ = ∏ v : V, (L v).card := Fintype.card_piFinset L

/-- **`L²`-to-TV bound.**  A uniform-reversible positive semidefinite chain `M` on `Ω(G, L)`
with spectral gap at least `γ` satisfies
`‖M^t(σ₀, ·) - μ‖_TV ≤ (1/2) e^{-γ t} (∏_v |L_v|)^{1/2}`. -/
theorem l2_to_tv {G : SimpleGraph V} [DecidableRel G.Adj] {L : V → Finset C}
    {M : (V → C) → (V → C) → ℝ} {γ : ℝ}
    (hM : IsRevPSDChain (Ω G L) M) (hgap : HasChainGap (Ω G L) M γ)
    {σ₀ : V → C} (hσ₀ : σ₀ ∈ Ω G L) (t : ℕ) :
    tvDist (Ω G L) (fun y => markovPow (Ω G L) M t σ₀ y) ≤
      (1 / 2 : ℝ) * Real.exp (-γ * (t : ℝ)) * Real.sqrt (∏ v : V, ((L v).card : ℝ)) := by
  refine (tvDist_le_of_gap hM hgap hσ₀ t).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine Real.sqrt_le_sqrt ?_
  have := Ω_card_le_prod G L
  exact_mod_cast this

end L2TV

section MixingTime

variable {V C : Type*} [Fintype V] [DecidableEq V] [DecidableEq C]

/-- **Mixing time from a unit-rate Poincaré inequality** (the form stated in the paper):
if `⟨f, L_G f⟩ ≥ κ Var(f)` with `κ > 0`, then for every `ε' ∈ (0, 1)`, every start `σ₀` and every
`t ≥ ⌈(n/κ)((1/2) ∑_v ln|L_v| + ln(1/ε'))⌉` the heat-bath chain satisfies
`‖P^t(σ₀, ·) - μ‖_TV ≤ ε'`; i.e. `t_mix(P, ε') ≤ ⌈(n/κ)((1/2) ∑_v ln|L_v| + ln(1/ε'))⌉`. -/
theorem mixing_time_bound {G : SimpleGraph V} [DecidableRel G.Adj] {L : V → Finset C}
    [Nonempty V] {κ : ℝ} (hκ : 0 < κ) (hgap : HasUnitRateGap G L κ)
    {ε' : ℝ} (hε'0 : 0 < ε') (hε'1 : ε' < 1) {σ₀ : V → C} (hσ₀ : σ₀ ∈ Ω G L) {t : ℕ}
    (ht : ⌈((Fintype.card V : ℝ) / κ) *
        ((1 / 2 : ℝ) * (∑ v : V, Real.log ((L v).card : ℝ)) + Real.log (1 / ε'))⌉₊ ≤ t) :
    tvDist (Ω G L) (fun y => markovPow (Ω G L) (heatBathKernel G L) t σ₀ y) ≤ ε' := by
  obtain ⟨_, _, hMix⟩ := heatBath_chain_gap_and_mixing hκ hgap
  refine hMix hε'0 hε'1 hσ₀ ?_
  have hn : (0 : ℝ) ≤ (Fintype.card V : ℝ) / κ := by positivity
  have hlog : Real.log (1 / (2 * ε')) ≤ Real.log (1 / ε') := by
    refine Real.log_le_log (by positivity) ?_
    rw [div_le_div_iff₀ (by positivity) hε'0]
    linarith
  have h1 : ((Fintype.card V : ℝ) / κ) *
        ((1 / 2 : ℝ) * (∑ v : V, Real.log ((L v).card : ℝ)) + Real.log (1 / (2 * ε'))) ≤
      ((Fintype.card V : ℝ) / κ) *
        ((1 / 2 : ℝ) * (∑ v : V, Real.log ((L v).card : ℝ)) + Real.log (1 / ε')) :=
    mul_le_mul_of_nonneg_left (by linarith) hn
  have h2 := Nat.le_ceil (((Fintype.card V : ℝ) / κ) *
        ((1 / 2 : ℝ) * (∑ v : V, Real.log ((L v).card : ℝ)) + Real.log (1 / ε')))
  have h3 : ((⌈((Fintype.card V : ℝ) / κ) *
        ((1 / 2 : ℝ) * (∑ v : V, Real.log ((L v).card : ℝ)) + Real.log (1 / ε'))⌉₊ : ℕ) : ℝ) ≤
      (t : ℝ) := by exact_mod_cast ht
  linarith

/-- Lemma C1(4) per ordered edge: `‖Q_u Q_v f‖² ≤ (1/2) Θ_{uv}(f) + (8/s₀) ‖Q_v f‖²`. -/
theorem lemma_C1_edge (F : SimpleGraph V) [DecidableRel F.Adj] (L : V → Finset C)
    {s₀ : ℝ} (hs0 : 0 < s₀) (hL : ∀ v, (F.degree v : ℝ) + s₀ ≤ (L v).card)
    {u v : V} (hadj : F.Adj u v) (f : (V → C) → ℝ) :
    finNormSq (Ω F L) (Qv F L u (Qv F L v f)) ≤
      (1 / 2) * ThetaUV F L u v f + (8 / s₀) * finNormSq (Ω F L) (Qv F L v f) := by
  have h := two_QuQv_normSq_le_adj L hs0 hL hadj f
  have e : (16 / s₀) * finNormSq (Ω F L) (Qv F L v f) =
      2 * ((8 / s₀) * finNormSq (Ω F L) (Qv F L v f)) := by ring
  linarith

end MixingTime

section Padding

variable {V C : Type*} [Fintype V] [DecidableEq V] [DecidableEq C]

/-- **Padding for list colourings.**  If every list has at least two colours and the
pendant-padded instance (each original vertex `v` receives `Δ - deg_G(v)` leaves with list `L_v`)
has unit-rate Poincaré constant `κ`, so does `(G, L)`.  (This is
`ColoringFiveQuarters.padded_poincare_transfer` without the `5Δ/4` hypothesis.) -/
theorem padding_lists (G : SimpleGraph V) [DecidableRel G.Adj] (Δ : ℕ)
    (L : V → Finset C) (hL2 : ∀ v, 2 ≤ (L v).card) (κ : ℝ)
    (hgap : HasUnitRateGap (paddedGraph G Δ) (paddedList G Δ L) κ) :
    HasUnitRateGap G L κ := by
  intro f
  calc
    κ * finVar (Ω G L) f
        = κ * finVar (Ω (paddedGraph G Δ) (paddedList G Δ L)) (liftFun G Δ f) := by
          rw [finVar_lift G Δ L hL2 f]
    _ ≤ finInner (Ω (paddedGraph G Δ) (paddedList G Δ L))
          (liftFun G Δ f)
          (Lop (paddedGraph G Δ) (paddedList G Δ L) (liftFun G Δ f)) :=
          hgap (liftFun G Δ f)
    _ ≤ finInner (Ω G L) f (Lop G L f) :=
          finInner_Lop_padded_le G Δ L hL2 f

omit [DecidableEq V] in
lemma paddedList_unifList (G : SimpleGraph V) [DecidableRel G.Adj] (Δ q : ℕ) :
    paddedList G Δ (unifList (V := V) q) = unifList (V := PaddedVertex G Δ) q := by
  funext x
  cases x <;> rfl

/-- **Lemma C3 (padding, `q`-colourings).**  Let `G` have maximum degree at most `Δ ≥ 1` and let
`q ≥ 2`.  The pendant-padded graph `F = paddedGraph G Δ` has maximum degree at most `Δ`, every
original vertex has degree exactly `Δ` in `F`, every leaf has degree `1`, and if `F` with all
lists `[q]` has unit-rate Poincaré constant `κ`, so does `G`. -/
theorem lemma_C3 (G : SimpleGraph V) [DecidableRel G.Adj] (Δ q : ℕ) (hΔ : 1 ≤ Δ) (hq : 2 ≤ q)
    (hdeg : ∀ v, G.degree v ≤ Δ) :
    (∀ x, (paddedGraph G Δ).degree x ≤ Δ) ∧
    (∀ v : V, (paddedGraph G Δ).degree (Sum.inl v) = Δ) ∧
    (∀ p, (paddedGraph G Δ).degree (Sum.inr p) = 1) ∧
    (∀ κ : ℝ, HasUnitRateGap (paddedGraph G Δ) (unifList q) κ →
      HasUnitRateGap G (unifList q) κ) := by
  refine ⟨paddedGraph_degree_le G Δ hdeg hΔ, fun v => paddedGraph_degree_orig G Δ v (hdeg v),
    fun p => paddedGraph_degree_pendant G Δ p, ?_⟩
  intro κ hgap
  refine padding_lists G Δ (unifList q) (fun v => by simpa [unifList] using hq) κ ?_
  rw [paddedList_unifList]
  exact hgap

end Padding

end ColoringTriangleFree
