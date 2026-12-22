import Endpoint.MultiWalshFrame
import Endpoint.Deplete

/-! # Strong induction for three-colour multigraph curvature

Deplete along the signed spare vector until a first site has zero mass.
The induction hypothesis covers smaller problems with arbitrary lists
in a common palette of at most three colours. Feasibility and positive
spares at every vertex are unnecessary.
-/

open Finset Filter Topology ColoringFiveQuarters Endpoint.Forest Endpoint.Palette
open scoped Classical

namespace Endpoint.Multi

universe u

variable {V : Type u} [Fintype V] [DecidableEq V]
  (M : Multi V) (L : V → Finset ℕ) (σ : V → ℕ)

/-- Weighted curvature with the signed spare of each winning tree. -/
def Bound (w : V → ℝ) : Prop :=
  ∀ c, Wins (M.trees L σ) (fun d => ∑ i ∈ d, w i) c → ∀ f,
    cost (fun k => ∑ i ∈ c k, M.spare L i)
      (slow (M.rows L σ) (M.weight L σ w) f) ≤
    2 * ∑ x, (total (M.rows L σ) (slow (M.rows L σ) (M.weight L σ w) f) x) ^ 2

/-- The boundary comparison (7) on the actual fibres of vertex deletion. -/
def Step : Prop :=
  (Ω M.support L).Nonempty →
    ∀ v, 0 < M.spare L v →
      ∀ w : V → ℝ, w v = 0 → (∀ i, i ≠ v → 0 < w i) →
        (∀ d e : Finset V, v ∉ d → v ∉ e → (∑ i ∈ d, w i) = (∑ i ∈ e, w i) → d = e) →
        ∀ c, Wins (M.trees L σ) (fun d => ∑ i ∈ d, w i) c →
          Bracket (M.rows L σ) (M.weight L σ w)
            (fun k => ∑ i ∈ c k, M.spare L i) (M.project L v) (M.spare L v)

private theorem bound_empty (h : ¬ (Ω M.support L).Nonempty) (w : V → ℝ) :
    M.Bound L σ w := by
  have : IsEmpty ↥(Ω M.support L) := ⟨fun x => h ⟨x.val, x.property⟩⟩
  intro c _ f
  simp [cost, slow, coeff]

/-- Removing the auxiliary assumption about subset sums after depletion.
The order of all strict subset comparisons persists near the initial mass. -/
theorem bound_of_genericAfter
    (h : ∀ w : V → ℝ, (∀ i, 0 < w i) → Generic w →
      GenericAfter (M.spare L) w → M.Bound L σ w)
    (w : V → ℝ) (hw : ∀ i, 0 < w i) (hg : Generic w) : M.Bound L σ w := by
  intro c hc f
  let b (z : V → ℝ) (k : M.Mode L σ) := ∑ i ∈ c k, z i
  let A := M.rows L σ
  have hb : M.weight L σ w = b w := funext (M.weight_eq L σ hc)
  rw [hb]
  have hs (k : M.Mode L σ) :
      Tendsto (fun z => slow A (b z) f k) (𝓝 w) (𝓝 (slow A (b w) f k)) := by
    have hcont : Continuous (fun z => b z k) :=
      continuous_finsetSum (c k) fun i _ => continuous_apply i
    have hp : 0 < b w k := by rw [← hb]; exact M.weight_pos L σ hw k
    exact tendsto_const_nhds.div (hcont.tendsto w) hp.ne'
  have ht (x : ↥(Ω M.support L)) :
      Tendsto (fun z => total A (slow A (b z) f) x) (𝓝 w)
        (𝓝 (total A (slow A (b w) f) x)) := by
    unfold total
    exact tendsto_finsetSum _ fun k _ => tendsto_const_nhds.mul (hs k)
  have hf : ∃ᶠ z in 𝓝 w,
      cost (fun k => ∑ i ∈ c k, M.spare L i) (slow A (b z) f) ≤
        2 * ∑ x, (total A (slow A (b z) f) x) ^ 2 := by
    refine (frequently_generic_depleted (M.spare L) w).mono ?_
    rintro z ⟨hz, hafter, hlt⟩
    have hp (i : V) : 0 < z i := by simpa using hlt ∅ {i} (by simpa using hw i)
    have hcz : Wins (M.trees L σ) (fun d => ∑ i ∈ d, z i) c := by
      refine fun k => ⟨(hc k).1, fun d hd => ?_⟩
      rcases ((hc k).2 d hd).lt_or_eq with he | he
      · exact (hlt _ _ he).le
      · rw [hg he]
    have hz' := h z hp hz hafter c hcz f
    rw [show M.weight L σ z = b z from funext (M.weight_eq L σ hcz)] at hz'
    exact hz'
  refine le_of_tendsto_of_tendsto_of_frequently ?_ ?_ hf
  · unfold cost
    exact tendsto_finsetSum _ fun k _ => tendsto_const_nhds.mul ((hs k).pow 2)
  · exact tendsto_const_nhds.mul (tendsto_finsetSum _ fun x _ => (ht x).pow 2)

omit [Fintype V] in
private lemma zero_tree {w : V → ℝ} {v : V} (hv : w v = 0)
    (hp : ∀ i, i ≠ v → 0 < w i) {d : Finset V} (hd : d.Nonempty)
    (hz : ∑ i ∈ d, w i = 0) : d = {v} := by
  have hn (i : V) : 0 ≤ w i := by
    by_cases hi : i = v
    · exact le_of_eq (hi ▸ hv.symm)
    · exact (hp i hi).le
  have he (i : V) (hi : i ∈ d) : i = v := by
    by_contra hne
    exact (hp i hne).not_ge ((single_le_sum (fun j _ => hn j) hi).trans_eq hz)
  obtain ⟨i, hi⟩ := hd
  exact Subset.antisymm (fun j hj => mem_singleton.mpr (he j hj))
    (singleton_subset_iff.mpr (he i hi ▸ hi))

/-- Depletion and the singleton frame reduce all positive generic masses
to the boundary comparison. Negative spare entries are allowed. -/
theorem bound_of_step (hs : M.Step L σ)
    (w : V → ℝ) (hw : ∀ i, 0 < w i) (hg : Generic w) : M.Bound L σ w := by
  by_cases hΩ : (Ω M.support L).Nonempty
  case neg => exact M.bound_empty L σ hΩ w
  refine M.bound_of_genericAfter L σ ?_ w hw hg
  intro u hu _ hgen c hc f
  rw [show M.weight L σ u = (fun k => ∑ i ∈ c k, u i) from funext (M.weight_eq L σ hc)]
  let r := M.spare L
  by_cases hr : ∃ i, 0 < r i
  · obtain ⟨t, v, ht, hrv, hv, hpos, hsep⟩ := exists_depletion r u hu hr hgen
    let u' := fun i => u i - t * r i
    have hn (i : V) : 0 ≤ u' i := by
      by_cases hi : i = v
      · exact le_of_eq (hi ▸ hv.symm)
      · exact (hpos i hi).le
    let W := fun d : Finset V => ∑ i ∈ d, u i
    let R := fun d : Finset V => ∑ i ∈ d, r i
    let W' := fun d : Finset V => ∑ i ∈ d, u' i
    have he (d : Finset V) : W d - t * R d = W' d := by
      simp only [W, R, W', u', sum_sub_distrib, mul_sum]
    have hW (k) (d) (hd : d ∈ M.trees L σ k) : 0 < W d :=
      sum_pos (fun i _ => hu i) (M.mark_nonempty L σ k hd)
    have hB (k) (d) (_ : d ∈ M.trees L σ k) : 0 ≤ W d - t * R d := by
      rw [he]
      exact sum_nonneg fun i _ => hn i
    choose d hd hmin using fun k => exists_min_image (M.trees L σ k) W'
      (M.trees_nonempty L σ k)
    have hd' : Wins (M.trees L σ) W' d := fun k => ⟨hd k, hmin k⟩
    have hd'' : Wins (M.trees L σ) (fun e => W e - t * R e) d := by
      simp_rw [he]
      exact hd'
    have hz (k) : W' (d k) = 0 → d k = {v} :=
      zero_tree (w := u') hv hpos (M.mark_nonempty L σ k (hd k))
    have hfast (k) : W' (d k) = 0 ↔ {v} ∈ M.trees L σ k := by
      constructor
      · intro hk
        rw [← hz k hk]
        exact hd k
      · intro hk
        exact le_antisymm ((hmin k _ hk).trans_eq ((sum_singleton _ _).trans hv))
          (sum_nonneg fun i _ => hn i)
    have hbr := hs hΩ v hrv u' hv hpos hsep d hd'
    rw [show M.weight L σ u' = fun k => W' (d k) from funext (M.weight_eq L σ hd')] at hbr
    have frame := M.singletonFrame L σ v (fun k => W' (d k)) hfast
    have H := curvature_of_bracket (M.rows L σ) f (π := M.project L v)
      (τ := r v) ht hW hB hc hd''
    dsimp only at H
    simp_rw [he] at H
    refine H (fun k hk => ?_) frame hbr
    rw [hz k hk]
    exact sum_singleton _ _
  · push Not at hr
    refine le_trans (b := 0) ?_ (mul_nonneg (by norm_num) (sum_nonneg fun _ _ => sq_nonneg _))
    exact sum_nonpos fun k _ => mul_nonpos_of_nonpos_of_nonneg
      (sum_nonpos fun i _ => hr i) (sq_nonneg _)

/-- Induction hypothesis available to deletion, contraction and pinning.
The vertex type, multigraph, palette, lists and masses may all change. -/
def Before (n : ℕ) : Prop :=
  ∀ (U : Type u) [Fintype U] [DecidableEq U], Fintype.card U < n →
    ∀ (N : Multi U) (T : Finset ℕ) (J : U → Finset ℕ) (τ : U → ℕ),
      T.card ≤ 3 → (∀ i, J i ⊆ T) →
      ∀ w : U → ℝ, (∀ i, 0 < w i) → Generic w → N.Bound J τ w

/-- Only the comparison at a depleted positive-spare vertex is needed
from the induction step. -/
def InductionStep : Prop :=
  ∀ (U : Type u) [Fintype U] [DecidableEq U]
    (N : Multi U) (T : Finset ℕ) (J : U → Finset ℕ) (τ : U → ℕ),
    T.card ≤ 3 → (∀ i, J i ⊆ T) → Before.{u} (Fintype.card U) → N.Step J τ

theorem before_of_induction (h : InductionStep.{u}) (n : ℕ) : Before.{u} n := by
  induction n with
  | zero =>
    intro U _ _ hU
    omega
  | succ n ih =>
    intro U _ _ hU N T J τ hT hJ
    refine N.bound_of_step J τ (h U N T J τ hT hJ ?_)
    intro W _ _ hW
    exact ih W (by omega)

theorem bound_of_induction (h : InductionStep.{u}) (N : Multi V) (T : Finset ℕ)
    (J : V → Finset ℕ) (τ : V → ℕ) (hT : T.card ≤ 3) (hJ : ∀ i, J i ⊆ T)
    (w : V → ℝ) (hw : ∀ i, 0 < w i) (hg : Generic w) : N.Bound J τ w :=
  before_of_induction h (Fintype.card V + 1) V (Nat.lt_succ_self _) N T J τ hT hJ w hw hg

end Endpoint.Multi
