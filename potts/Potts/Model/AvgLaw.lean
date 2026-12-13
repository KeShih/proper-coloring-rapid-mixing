import Potts.Model.Weight
import Potts.Prob.EfronStein

/-! # The conditional flag law given a state (FLAGS.md §3)

Flag configurations are encoded as subsets of the coordinate set
`coords G = E(G) ⊕ V`: an edge coordinate is on when the edge is hard and a
site coordinate is on when its blank is enabled. The prior is the product
Bernoulli law `bern (piFlag G β lam) (coords G)`.

At a state `x`, the joint weight `prior F · 1[x ∈ Ω_F]` factors as
`pottsCore x · bern (piCond x) (coords G)`, where the conditional law
`piCond x` forces monochromatic edges soft (probability `0`) and blank
sites on (probability `1`) and keeps the prior on all other coordinates.
Efron–Stein for this conditional product law gives the lower bound
`2 ‖L f‖² ≥ 2 Σ_F ρ(F) Σ_{x ∈ Ω_F} (L_F f x)² - 2 Σ_x μ(x) Σ_k esTerm x k`
(`two_genNormSq_ge`).
-/

open Finset ColoringFiveQuarters

namespace Potts

namespace FlagAvg

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]
  (G : SimpleGraph V) [DecidableRel G.Adj] (β : Sym2 V → ℝ) (lam : V → ℝ)
  (A : V → Finset ℕ) (p : ℕ)

set_option linter.unusedSectionVars false

/-! ### Generic facts about the product Bernoulli law -/

section Bern

variable {κ : Type*} [DecidableEq κ]

theorem bern_eq_prod (π : κ → ℝ) {K U : Finset κ} (hU : U ⊆ K) :
    bern π K U = ∏ k ∈ K, if k ∈ U then π k else 1 - π k := by
  rw [prod_ite, bern]
  have h1 : K.filter (· ∈ U) = U := by
    ext i
    simp only [mem_filter]
    exact ⟨fun h => h.2, fun h => ⟨hU h, h⟩⟩
  have h2 : K.filter (fun i => i ∉ U) = K \ U := by
    ext i
    simp
  rw [h1, h2]

theorem bern_nonneg' {π : κ → ℝ} (hπ : ∀ k, 0 ≤ π k ∧ π k ≤ 1) (K U : Finset κ) :
    0 ≤ bern π K U :=
  mul_nonneg (prod_nonneg fun k _ => (hπ k).1)
    (prod_nonneg fun k _ => sub_nonneg.mpr (hπ k).2)

theorem bern_insert (π : κ → ℝ) {K U : Finset κ} {k : κ} (_hk : k ∈ K)
    (hU : U ⊆ K.erase k) : bern π K (insert k U) = π k * bern π (K.erase k) U := by
  have hkU : k ∉ U := fun h => by simpa using hU h
  unfold bern
  rw [prod_insert hkU]
  have : K \ insert k U = K.erase k \ U := by
    ext i
    simp only [mem_sdiff, mem_insert, mem_erase]
    tauto
  rw [this]
  ring

theorem bern_of_notMem (π : κ → ℝ) {K U : Finset κ} {k : κ} (hk : k ∈ K)
    (hU : U ⊆ K.erase k) : bern π K U = (1 - π k) * bern π (K.erase k) U := by
  have hkU : k ∉ U := fun h => by simpa using hU h
  unfold bern
  have : K \ U = insert k (K.erase k \ U) := by
    ext i
    simp only [mem_sdiff, mem_insert, mem_erase]
    constructor
    · rintro ⟨hi, hiU⟩
      by_cases h : i = k
      · exact Or.inl h
      · exact Or.inr ⟨⟨h, hi⟩, hiU⟩
    · rintro (h | ⟨⟨_, hi⟩, hiU⟩)
      · exact ⟨h ▸ hk, h ▸ hkU⟩
      · exact ⟨hi, hiU⟩
  rw [this, prod_insert (by simp)]
  ring

/-- Splitting a sum over subsets of `K` according to one coordinate. -/
theorem sum_powerset_split {k : κ} {K : Finset κ} (hk : k ∈ K) (g : Finset κ → ℝ) :
    ∑ U ∈ K.powerset, g U = ∑ U ∈ (K.erase k).powerset, (g U + g (insert k U)) := by
  conv_lhs => rw [← insert_erase hk]
  rw [sum_powerset_insert (notMem_erase k K), sum_add_distrib]

/-- Integrating out one coordinate of the product law. -/
theorem sum_bern_split (π : κ → ℝ) {k : κ} {K : Finset κ} (hk : k ∈ K) (g : Finset κ → ℝ) :
    ∑ U ∈ K.powerset, bern π K U * g U =
      ∑ U ∈ (K.erase k).powerset,
        bern π (K.erase k) U * ((1 - π k) * g U + π k * g (insert k U)) := by
  rw [sum_powerset_split hk]
  refine sum_congr rfl fun U hU => ?_
  rw [mem_powerset] at hU
  rw [bern_of_notMem π hk hU, bern_insert π hk hU]
  ring

end Bern

/-! ### Encoding flag configurations -/

/-- Flag coordinates: edges of `G` (on = hard) and sites (on = blank enabled). -/
def coords : Finset (Sym2 V ⊕ V) := G.edgeFinset.disjSum univ

/-- Prior probability that a flag coordinate is on. -/
def piFlag : Sym2 V ⊕ V → ℝ :=
  Sum.elim (fun e => if e ∈ G.edgeFinset then 1 - β e else 0) lam

/-- Conditional probability, given the state `x`, that a flag coordinate is on. -/
def piCond (x : V → ℕ) : Sym2 V ⊕ V → ℝ :=
  Sum.elim (fun e => if e ∈ mono G x then 0 else if e ∈ G.edgeFinset then 1 - β e else 0)
    (fun v => if v ∈ blanks p x then 1 else lam v)

/-- The flag configuration whose on-set is `U`. -/
abbrev dec (U : Finset (Sym2 V ⊕ V)) : Finset (Sym2 V) × Finset V := (U.toLeft, U.toRight)

/-- Closed-form weight of a state, without the state indicator. -/
def pottsCore (x : V → ℕ) : ℝ := (∏ v ∈ blanks p x, lam v) * ∏ e ∈ mono G x, β e

theorem mem_coords_inl {e : Sym2 V} : Sum.inl e ∈ coords G ↔ e ∈ G.edgeFinset := by
  simp [coords]

theorem mem_coords_inr (v : V) : Sum.inr v ∈ coords G := by
  simp [coords]

theorem sum_flags_eq (h : Finset (Sym2 V) × Finset V → ℝ) :
    ∑ F ∈ flags G, h F = ∑ U ∈ (coords G).powerset, h (dec U) := by
  symm
  refine sum_nbij' dec (fun F => F.1.disjSum F.2) ?_ ?_ ?_ ?_ ?_
  · intro U hU
    rw [mem_powerset, coords, subset_disjSum] at hU
    simp only [dec, flags, mem_product, mem_powerset, mem_univ, and_true]
    exact hU.1
  · intro F hF
    simp only [flags, mem_product, mem_powerset, mem_univ, and_true] at hF
    rw [mem_powerset, coords]
    exact disjSum_mono hF (subset_univ _)
  · intro U _
    exact toLeft_disjSum_toRight
  · intro F _
    simp [dec]
  · intro U _
    rfl

theorem dec_fst_subset {U : Finset (Sym2 V ⊕ V)} (hU : U ⊆ coords G) :
    (dec U).1 ⊆ G.edgeFinset := by
  rw [coords, subset_disjSum] at hU
  exact hU.1

theorem piFlag_mem (hβ : ∀ e ∈ G.edgeFinset, 0 ≤ β e ∧ β e ≤ 1)
    (hlam : ∀ v, 0 ≤ lam v ∧ lam v ≤ 1) (k : Sym2 V ⊕ V) :
    0 ≤ piFlag G β lam k ∧ piFlag G β lam k ≤ 1 := by
  rcases k with e | v
  · simp only [piFlag, Sum.elim_inl]
    split_ifs with he
    · have := hβ e he
      constructor <;> linarith
    · norm_num
  · exact hlam v

theorem piCond_mem (hβ : ∀ e ∈ G.edgeFinset, 0 ≤ β e ∧ β e ≤ 1)
    (hlam : ∀ v, 0 ≤ lam v ∧ lam v ≤ 1) (x : V → ℕ) (k : Sym2 V ⊕ V) :
    0 ≤ piCond G β lam p x k ∧ piCond G β lam p x k ≤ 1 := by
  rcases k with e | v
  · simp only [piCond, Sum.elim_inl]
    split_ifs with h1 he
    · norm_num
    · have := hβ e he
      constructor <;> linarith
    · norm_num
  · simp only [piCond, Sum.elim_inr]
    split_ifs
    · norm_num
    · exact hlam v

theorem piFlag_inl {e : Sym2 V} (he : e ∈ G.edgeFinset) :
    piFlag G β lam (Sum.inl e) = 1 - β e := by
  simp only [piFlag, Sum.elim_inl, if_pos he]

theorem piFlag_inr (v : V) : piFlag G β lam (Sum.inr v) = lam v := rfl

theorem pottsCore_nonneg (hβ : ∀ e ∈ G.edgeFinset, 0 ≤ β e ∧ β e ≤ 1)
    (hlam : ∀ v, 0 ≤ lam v ∧ lam v ≤ 1) (x : V → ℕ) : 0 ≤ pottsCore G β lam p x :=
  mul_nonneg (prod_nonneg fun v _ => (hlam v).1)
    (prod_nonneg fun e he => (hβ e (filter_subset _ _ he)).1)

/-- The prior is the product Bernoulli law of the coordinates. -/
theorem prior_dec {U : Finset (Sym2 V ⊕ V)} (hU : U ⊆ coords G) :
    prior G β lam (dec U) = bern (piFlag G β lam) (coords G) U := by
  rw [bern_eq_prod _ hU, coords, prod_disjSum]
  unfold prior dec
  congr 1
  · refine prod_congr rfl fun e he => ?_
    simp only [mem_toLeft, piFlag_inl G β lam he]
    split_ifs <;> ring
  · refine prod_congr rfl fun v _ => ?_
    simp only [mem_toRight, piFlag_inr]

/-- The joint weight at a state is its closed-form weight times the
conditional product law of the flags. -/
theorem cond_dec (hA : ∀ v, A v ⊆ range p) {x : V → ℕ} (hx : x ∈ states A p)
    {U : Finset (Sym2 V ⊕ V)} (hU : U ⊆ coords G) :
    bern (piFlag G β lam) (coords G) U * (if x ∈ inst A p (dec U) then 1 else 0) =
      pottsCore G β lam p x * bern (piCond G β lam p x) (coords G) U := by
  rw [← prior_dec G β lam hU]
  refine (prior_mul_indicator G β lam A p hA (dec_fst_subset G hU) U.toRight hx).trans ?_
  rw [pottsCore, bern_eq_prod _ hU, coords, prod_disjSum]
  congr 2
  · refine prod_congr rfl fun e he => ?_
    simp only [piCond, Sum.elim_inl, if_pos he, mem_toLeft]
  · refine prod_congr rfl fun v _ => ?_
    simp only [piCond, Sum.elim_inr, mem_toRight]

/-! ### The conditional Efron–Stein bound -/

/-- The generator of the instance with on-set `U`, at the state `x`. -/
def phi (w : V → ℝ) (f : (V → ℕ) → ℝ) (x : V → ℕ) (U : Finset (Sym2 V ⊕ V)) : ℝ :=
  gen (hard U.toLeft) (flagList A p U.toRight) w f x

/-- The Efron–Stein term of the coordinate `k` for the conditional law at `x`. -/
def esTerm (w : V → ℝ) (f : (V → ℕ) → ℝ) (x : V → ℕ) (k : Sym2 V ⊕ V) : ℝ :=
  piCond G β lam p x k * (1 - piCond G β lam p x k) *
    ∑ U ∈ ((coords G).erase k).powerset,
      bern (piCond G β lam p x) ((coords G).erase k) U *
        (phi A p w f x (insert k U) - phi A p w f x U) ^ 2

theorem inst_subset_states (F : Finset (Sym2 V) × Finset V) : inst A p F ⊆ states A p := by
  intro x hx
  simp only [inst, Ω, mem_filter, Fintype.mem_piFinset] at hx
  simp only [states, Fintype.mem_piFinset]
  intro v
  have h := hx.1 v
  unfold flagList at h
  split_ifs at h
  · exact h
  · exact mem_insert_of_mem h

/-- A sum over the states restricted to an instance. -/
theorem sum_states_ite (F : Finset (Sym2 V) × Finset V) (g : (V → ℕ) → ℝ) :
    ∑ x ∈ states A p, (if x ∈ inst A p F then g x else 0) = ∑ x ∈ inst A p F, g x := by
  rw [← sum_filter]
  congr 1
  ext x
  simp only [mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨inst_subset_states A p F h, h⟩⟩

/-- Rewriting an averaged quantity at `x` through the conditional law. -/
theorem sum_flags_cond (hA : ∀ v, A v ⊆ range p) {x : V → ℕ} (hx : x ∈ states A p)
    (g : Finset (Sym2 V) × Finset V → ℝ) :
    ∑ F ∈ flags G, prior G β lam F * (if x ∈ inst A p F then g F else 0) =
      pottsCore G β lam p x *
        ∑ U ∈ (coords G).powerset, bern (piCond G β lam p x) (coords G) U * g (dec U) := by
  rw [sum_flags_eq, mul_sum]
  refine sum_congr rfl fun U hU => ?_
  rw [mem_powerset] at hU
  have h := cond_dec G β lam A p hA hx hU
  rw [prior_dec G β lam hU]
  calc bern (piFlag G β lam) (coords G) U * (if x ∈ inst A p (dec U) then g (dec U) else 0)
      = (bern (piFlag G β lam) (coords G) U * (if x ∈ inst A p (dec U) then 1 else 0)) *
          g (dec U) := by split_ifs <;> ring
    _ = _ := by rw [h]; ring

theorem weight_eq_pottsCore (hA : ∀ v, A v ⊆ range p) {x : V → ℕ} (hx : x ∈ states A p) :
    weight G β lam A p x = pottsCore G β lam p x := by
  rw [weight_eq_potts G β lam A p hA, potts_of_mem G β lam A p hx, pottsCore]

/-- Efron–Stein at one state: the averaged square exceeds the square of the
average by at most the conditional single-flag variances. -/
theorem cond_variance_bound (hA : ∀ v, A v ⊆ range p)
    (hβ : ∀ e ∈ G.edgeFinset, 0 ≤ β e ∧ β e ≤ 1) (hlam : ∀ v, 0 ≤ lam v ∧ lam v ≤ 1)
    (w : V → ℝ) (f : (V → ℕ) → ℝ) {x : V → ℕ} (hx : x ∈ states A p) :
    ∑ F ∈ flags G, prior G β lam F *
        (if x ∈ inst A p F then gen (hard F.1) (flagList A p F.2) w f x ^ 2 else 0) -
      pottsCore G β lam p x * ∑ k ∈ coords G, esTerm G β lam A p w f x k ≤
      avgGen G β lam A p w f x ^ 2 / weight G β lam A p x := by
  have hsq : ∑ F ∈ flags G, prior G β lam F *
        (if x ∈ inst A p F then gen (hard F.1) (flagList A p F.2) w f x ^ 2 else 0) =
      pottsCore G β lam p x * ∑ U ∈ (coords G).powerset,
        bern (piCond G β lam p x) (coords G) U * phi A p w f x U ^ 2 :=
    sum_flags_cond G β lam A p hA hx (fun F => gen (hard F.1) (flagList A p F.2) w f x ^ 2)
  have hav : avgGen G β lam A p w f x =
      pottsCore G β lam p x * ∑ U ∈ (coords G).powerset,
        bern (piCond G β lam p x) (coords G) U * phi A p w f x U :=
    sum_flags_cond G β lam A p hA hx (fun F => gen (hard F.1) (flagList A p F.2) w f x)
  have hes : ∑ U ∈ (coords G).powerset,
        bern (piCond G β lam p x) (coords G) U * phi A p w f x U ^ 2 -
      (∑ U ∈ (coords G).powerset,
        bern (piCond G β lam p x) (coords G) U * phi A p w f x U) ^ 2 ≤
      ∑ k ∈ coords G, esTerm G β lam A p w f x k :=
    efron_stein _ (piCond_mem G β lam p hβ hlam x) (coords G) (phi A p w f x)
  have hc0 := pottsCore_nonneg G β lam p hβ hlam x
  rw [hsq, hav, weight_eq_pottsCore G β lam A p hA hx]
  generalize pottsCore G β lam p x = c at hc0 ⊢
  generalize ∑ k ∈ coords G, esTerm G β lam A p w f x k = E at hes ⊢
  generalize ∑ U ∈ (coords G).powerset,
    bern (piCond G β lam p x) (coords G) U * phi A p w f x U ^ 2 = s at hes ⊢
  generalize ∑ U ∈ (coords G).powerset,
    bern (piCond G β lam p x) (coords G) U * phi A p w f x U = m at hes ⊢
  have hdiv : (c * m) ^ 2 / c = c * m ^ 2 := by
    rcases hc0.eq_or_lt with h0 | hpos
    · rw [← h0]; simp
    · field_simp
  rw [hdiv]
  have key := mul_le_mul_of_nonneg_left hes hc0
  rw [mul_sub] at key
  linarith

/-- Summed lower bound on `2 ‖L f‖²`: the averaged instance norms minus the
conditional single-flag variances. -/
theorem two_genNormSq_ge (hA : ∀ v, A v ⊆ range p)
    (hβ : ∀ e ∈ G.edgeFinset, 0 ≤ β e ∧ β e ≤ 1) (hlam : ∀ v, 0 ≤ lam v ∧ lam v ≤ 1)
    (w : V → ℝ) (f : (V → ℕ) → ℝ) :
    2 * ∑ F ∈ flags G, prior G β lam F *
        ∑ x ∈ inst A p F, gen (hard F.1) (flagList A p F.2) w f x ^ 2 -
      2 * ∑ x ∈ states A p, pottsCore G β lam p x * ∑ k ∈ coords G, esTerm G β lam A p w f x k ≤
      2 * genNormSq G β lam A p w f := by
  have h1 : ∑ F ∈ flags G, prior G β lam F *
      ∑ x ∈ inst A p F, gen (hard F.1) (flagList A p F.2) w f x ^ 2 =
      ∑ x ∈ states A p, ∑ F ∈ flags G, prior G β lam F *
        (if x ∈ inst A p F then gen (hard F.1) (flagList A p F.2) w f x ^ 2 else 0) := by
    rw [sum_comm]
    refine sum_congr rfl fun F _ => ?_
    rw [← mul_sum, sum_states_ite]
  have h2 : ∑ x ∈ states A p, (∑ F ∈ flags G, prior G β lam F *
        (if x ∈ inst A p F then gen (hard F.1) (flagList A p F.2) w f x ^ 2 else 0) -
      pottsCore G β lam p x * ∑ k ∈ coords G, esTerm G β lam A p w f x k) ≤
      genNormSq G β lam A p w f :=
    sum_le_sum fun x hx => cond_variance_bound G β lam A p hA hβ hlam w f hx
  rw [sum_sub_distrib] at h2
  rw [h1]
  linarith

/-- Evaluating the Efron–Stein term of one coordinate from a pointwise
identity between the conditional and the prior laws. -/
theorem sum_esTerm_eq (w : V → ℝ) (f : (V → ℕ) → ℝ) (k : Sym2 V ⊕ V) (a : ℝ)
    (I : Finset (Sym2 V ⊕ V) → Finset (V → ℕ))
    (hI : ∀ U, I U ⊆ states A p)
    (hpt : ∀ x ∈ states A p, ∀ U ⊆ (coords G).erase k,
      pottsCore G β lam p x * (piCond G β lam p x k * (1 - piCond G β lam p x k)) *
          bern (piCond G β lam p x) ((coords G).erase k) U =
        a * bern (piFlag G β lam) ((coords G).erase k) U * (if x ∈ I U then 1 else 0)) :
    ∑ x ∈ states A p, pottsCore G β lam p x * esTerm G β lam A p w f x k =
      a * ∑ U ∈ ((coords G).erase k).powerset, bern (piFlag G β lam) ((coords G).erase k) U *
        ∑ x ∈ I U, (phi A p w f x (insert k U) - phi A p w f x U) ^ 2 := by
  have hstep : ∀ x ∈ states A p, pottsCore G β lam p x * esTerm G β lam A p w f x k =
      ∑ U ∈ ((coords G).erase k).powerset,
        a * bern (piFlag G β lam) ((coords G).erase k) U *
          (if x ∈ I U then (phi A p w f x (insert k U) - phi A p w f x U) ^ 2 else 0) := by
    intro x hx
    unfold esTerm
    rw [← mul_assoc, mul_sum]
    refine sum_congr rfl fun U hU => ?_
    have h := hpt x hx U (mem_powerset.mp hU)
    calc _ = (pottsCore G β lam p x * (piCond G β lam p x k * (1 - piCond G β lam p x k)) *
          bern (piCond G β lam p x) ((coords G).erase k) U) *
          (phi A p w f x (insert k U) - phi A p w f x U) ^ 2 := by ring
      _ = _ := by rw [h]; split_ifs <;> ring
  rw [sum_congr rfl hstep, sum_comm, mul_sum]
  refine sum_congr rfl fun U _ => ?_
  rw [← mul_sum, mul_assoc]
  congr 2
  rw [← sum_filter]
  congr 1
  ext x
  simp only [mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨hI U h, h⟩⟩

end

end FlagAvg

end Potts
