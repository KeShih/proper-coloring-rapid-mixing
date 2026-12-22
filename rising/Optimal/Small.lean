import Optimal.Structure
import Optimal.SmallSupport
import Optimal.SmallScalar
import Optimal.SmallPath

/-!
# Entropy factorization for a bounded number of live sites

We bound single-site increments of a density by its conditional entropy,
using the total mass as a uniform upper bound. Recoloring paths then control
all increments. The resulting constant depends only on the palette size and
the bound on the number of live sites.
-/

open Finset ColoringFiveQuarters Endpoint.Pinning

noncomputable section
namespace Optimal

def smallConst (q m : ℕ) : ℝ := 16 * 9 ^ m * ((q : ℝ) ^ m) ^ 2

lemma smallConst_nonneg (q m : ℕ) : 0 ≤ smallConst q m := by
  unfold smallConst
  positivity

namespace Small

lemma ent_zero {α : Type*} {T : Finset α} {f : α → ℝ}
    (hf : ∀ x ∈ T, 0 ≤ f x) (hz : finE T f = 0) : ent T f = 0 := by
  have he : ∀ x ∈ T, phi (f x) = 0 := by
    intro x hx
    have h := value_le hf hx
    rw [hz, mul_zero] at h
    simp [phi, h.antisymm (hf x hx)]
  rw [ent, finE_congr _ he, hz]
  simp [phi, finE]

lemma ent_bound {α : Type*} {T : Finset α} {f : α → ℝ} {K : ℝ}
    (hT : T.Nonempty) (hf : ∀ x ∈ T, 0 ≤ f x) (hp : 0 < finE T f)
    (h : ∀ x ∈ T, ∀ y ∈ T, (f x - f y)^2 ≤ K) : finE T f * ent T f ≤ K := by
  have he : finE T (fun x => smallDiff (f x) (finE T f)) = ent T f := by
    unfold smallDiff ent
    rw [finE_sub, finE_sub, finE_const _ hT, finE_smul, finE_sub, finE_const _ hT,
      sub_self, mul_zero, sub_zero]
  rw [← he, ← finE_smul]
  refine (finE_mono T (g := fun _ => K) ?_).trans_eq (finE_const _ hT _)
  intro x hx
  exact (smallDiff_upper (hf x hx) hp).trans (center_le hT h hx)

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {q : ℕ} {s : Finset V} {σ x y : V → ℕ} {i : V} {f : (V → ℕ) → ℝ}

lemma site_diff (G : SimpleGraph V) [DecidableRel G.Adj] (q : ℕ) (σ : V → ℕ)
    (hi : i ∈ s) (f : (V → ℕ) → ℝ) :
    site G q (pinned G (unifList q) s σ) i f = finE (pinned G (unifList q) s σ)
      (fun x => smallDiff (f x) (Pv G (unifList q) i f x)) := by
  unfold smallDiff
  rw [finE_sub, center_zero G q σ hi f (fun t => Real.log t + 1), sub_zero]
  rfl

lemma diff_nonneg (hf : ∀ x ∈ pinned G (unifList q) s σ, 0 ≤ f x) (hi : i ∈ s)
    (x : V → ℕ) (hx : x ∈ pinned G (unifList q) s σ) :
    0 ≤ smallDiff (f x) (Pv G (unifList q) i f x) := by
  obtain ⟨hb, _, hz⟩ := site_mean hi hf hx
  rcases hb.eq_or_lt with he | hp
  · simp [smallDiff, hz he.symm, ← he]
  · exact (sq_nonneg _).trans (smallDiff_sqrt (hf x hx) hp)

lemma site_nonneg (hf : ∀ x ∈ pinned G (unifList q) s σ, 0 ≤ f x) (hi : i ∈ s) :
    0 ≤ site G q (pinned G (unifList q) s σ) i f := by
  rw [site_diff G q σ hi]
  exact finE_nonneg _ (diff_nonneg hf hi)

/-- The local cost bounds the squared residual at each state. -/
lemma residual (hf : ∀ x ∈ pinned G (unifList q) s σ, 0 ≤ f x) (hi : i ∈ s)
    (hx : x ∈ pinned G (unifList q) s σ) :
    let T := pinned G (unifList q) s σ
    (f x - Pv G (unifList q) i f x)^2 ≤
      4 * (T.card * finE T f) * (T.card * site G q T i f) := by
  let T := pinned G (unifList q) s σ
  obtain ⟨hb, hbM, hz⟩ := site_mean hi hf hx
  have hM : 0 ≤ (T.card : ℝ) * finE T f := hb.trans hbM
  rcases hb.eq_or_lt with he | hp
  · have hn := site_nonneg hf hi
    simp only [hz he.symm, ← he, sub_self, zero_pow (by decide : 2 ≠ 0)]
    exact mul_nonneg (mul_nonneg (by norm_num) hM) (mul_nonneg (Nat.cast_nonneg _) hn)
  · refine (smallDiff_lower (hf x hx) hp (value_le hf hx) hbM).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (by norm_num) hM)
    rw [site_diff G q σ hi]
    exact value_le (diff_nonneg hf hi) hx

lemma step (hf : ∀ x ∈ pinned G (unifList q) s σ, 0 ≤ f x) (hi : i ∈ s)
    (hx : x ∈ pinned G (unifList q) s σ) (hy : y ∈ pinned G (unifList q) s σ)
    (h : ∀ j, j ≠ i → x j = y j) :
    let T := pinned G (unifList q) s σ
    (f x - f y)^2 ≤ 16 * (T.card : ℝ)^2 * finE T f * (∑ j ∈ s, site G q T j f) := by
  let T := pinned G (unifList q) s σ
  have hx' := residual hf hi hx
  have hy' := residual hf hi hy
  rw [← same_mean hx hy h f] at hy'
  have h0 : 0 ≤ finE T f := finE_nonneg _ hf
  calc
    _ ≤ 16 * (T.card : ℝ)^2 * finE T f * site G q T i f := by
      linarith only [hx', hy', sq_nonneg (f x + f y - 2 * Pv G (unifList q) i f x)]
    _ ≤ _ := mul_le_mul_of_nonneg_left (single_le_sum (fun _ hj => site_nonneg hf hj) hi)
      (by positivity)

end Small

/-- Uniform entropy factorization on every feasible pinning of at most `m` sites. -/
theorem small_pinnedAT {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {q m : ℕ} {s : Finset V} {σ : V → ℕ}
    (hq : G.maxDegree + 2 ≤ q) (hσ : σ ∈ Ω G (unifList q)) (hs : s.card ≤ m) :
    PinnedAT G q s σ (fun _ => smallConst q m) := by
  intro f hf
  let T := pinned G (unifList q) s σ
  let E := ∑ j ∈ s, site G q T j f
  have hE : 0 ≤ E := sum_nonneg fun _ hi => Small.site_nonneg hf hi
  rw [← mul_sum]
  change ent T f ≤ smallConst q m * E
  rcases (finE_nonneg T hf).eq_or_lt with hz | hp
  · rw [Small.ent_zero hf hz.symm]
    exact mul_nonneg (smallConst_nonneg q m) hE
  have hK : 0 ≤ 16 * (T.card : ℝ)^2 * finE T f * E := by positivity
  apply le_of_mul_le_mul_left _ hp
  calc
    _ ≤ 9^s.card * (16 * (T.card : ℝ)^2 * finE T f * E) := by
      apply Small.ent_bound (pinned_nonempty hσ s) hf hp
      exact small_path hq f hK (fun _ hi _ hx _ hy h => Small.step hf hi hx hy h)
    _ ≤ 9^m * (16 * ((q : ℝ)^m)^2 * finE T f * E) := by
      have hc : (T.card : ℝ) ≤ (q : ℝ)^m := Small.card_bound hq hs
      gcongr
      norm_num
    _ = _ := by unfold smallConst; ring

end Optimal
