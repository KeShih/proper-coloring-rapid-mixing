import Endpoint.Deplete
import Endpoint.SectorLimit
import Endpoint.SingleFrame
import Endpoint.PairSum

/-! # Reduction of curvature on a fixed exterior to the deletion bracket -/

open Finset Endpoint.Forest

namespace Endpoint.Palette

variable {V : Type*} [Fintype V] [DecidableEq V]
  (G : SimpleGraph V) [DecidableRel G.Adj] (L : V → Finset ℕ)
  (s : Finset V) (σ : V → ℕ) (T : Finset ℕ) (e : V → Option ℕ)

/-- The deletion comparison (7) at a site whose mass has just reached zero. -/
def SectorStep : Prop :=
  let r := localSpare G L s σ T e
  let A := psi G L s σ T e
  let D := fun k : ↥(modes G L s σ T e) => Walsh.trees (B G L s σ) k.val
  ∀ v, e v = none → 0 < r v →
    ∀ w' : V → ℝ, w' v = 0 → (∀ i, i ≠ v → 0 < w' i) →
      (∀ d f : Finset V, v ∉ d → v ∉ f → (∑ i ∈ d, w' i) = (∑ i ∈ f, w' i) → d = f) →
      ∀ d, Wins D (fun E => ∑ i ∈ E, w' i) d →
        Bracket A (fun k => ∑ i ∈ d k, w' i) (fun k => ∑ i ∈ d k, r i)
          (project G L s σ T e v) (r v)

omit [Fintype V] in
private lemma sum_zero_iff_singleton {w' : V → ℝ} {v : V}
    (hv : w' v = 0) (hpos : ∀ i, i ≠ v → 0 < w' i) {d : Finset V} (hd : d.Nonempty) :
    (∑ i ∈ d, w' i) = 0 ↔ d = {v} := by
  have hn (i : V) : 0 ≤ w' i := by
    by_cases hi : i = v
    · simp [hi,hv]
    · exact (hpos i hi).le
  constructor
  · intro h
    have he (i : V) (hi : i ∈ d) : i = v := by
      by_contra hne
      have hle := single_le_sum (f := w') (fun j _ => hn j) hi
      exact (hpos i hne).not_ge (hle.trans_eq h)
    obtain ⟨i,hi⟩ := hd
    obtain rfl := he i hi
    exact Subset.antisymm (fun j hj => mem_singleton.mpr (he j hj))
      (singleton_subset_iff.mpr hi)
  · rintro rfl
    exact (sum_singleton _ _).trans hv

/-- Deplete the masses to the first zero, invoke the singleton frame there,
and remove the extra distinctness condition by the sector limit. -/
theorem sectorBound_of_step (hs : SectorStep G L s σ T e)
    (w : V → ℝ) (hw : ∀ i, 0 < w i) (hg : Generic w) :
    SectorBound G L s σ T e (localSpare G L s σ T e) w := by
  classical
  let r := localSpare G L s σ T e
  refine sectorBound_of_genericAfter G L s σ T e r ?_ w hw hg
  intro u hu _ hgen c hc f
  by_cases hr : ∃ i, 0 < r i
  · obtain ⟨t,v,ht,hrv,hv,hpos,hsep⟩ := exists_depletion r u hu hr hgen
    have he : e v = none := by
      by_contra h
      simp [r,localSpare,h] at hrv
    let u' := fun i => u i - t * r i
    have hn (i : V) : 0 ≤ u' i := by
      by_cases hi : i = v
      · exact le_of_eq (hi ▸ hv.symm)
      · exact (hpos i hi).le
    let D := fun k : ↥(modes G L s σ T e) => Walsh.trees (B G L s σ) k.val
    let W := fun d : Finset V => ∑ i ∈ d, u i
    let R := fun d : Finset V => ∑ i ∈ d, r i
    let W' := fun d : Finset V => ∑ i ∈ d, u' i
    have hmass (d : Finset V) : W d - t * R d = W' d := by
      simp only [W,R,W',u',sum_sub_distrib,mul_sum]
    have hW (k) (d) (hd : d ∈ D k) : 0 < W d :=
      sum_pos (fun i _ => hu i) (active_mark hd).ne
    have hB (k) (d) (_ : d ∈ D k) : 0 ≤ W d - t * R d := by
      rw [hmass]
      exact sum_nonneg fun i _ => hn i
    have hwin (k) : ∃ d ∈ D k, ∀ E ∈ D k, W' d ≤ W' E :=
      exists_min_image (D k) W' (Walsh.trees_nonempty _ k.val)
    choose d hd hmin using hwin
    have hd' : Wins D W' d := fun k => ⟨hd k, hmin k⟩
    have hd'' : Wins D (fun E => W E - t * R E) d := by
      simp_rw [hmass]
      exact hd'
    have hzero (k) : W' (d k) = 0 ↔ d k = {v} :=
      sum_zero_iff_singleton (w' := u') (v := v) hv hpos (active_mark (hd k)).ne
    have hfast (k) : W' (d k) = 0 ↔ {v} ∈ D k := by
      constructor
      · intro h
        rw [← (hzero k).mp h]
        exact hd k
      · intro h
        apply le_antisymm
        · exact (hmin k _ h).trans_eq ((sum_singleton _ _).trans hv)
        · exact sum_nonneg fun i _ => hn i
    have hbr := hs v he hrv u' hv hpos hsep d hd'
    have frame := singletonFrame he (fun k => W' (d k)) hfast
    have H := curvature_of_bracket (psi G L s σ T e) f (π := project G L s σ T e v)
      (τ := r v) ht hW hB hc hd''
    dsimp only at H
    simp_rw [hmass] at H
    refine H (fun k hk => ?_) frame hbr
    rw [(hzero k).mp hk]
    exact sum_singleton _ _
  · push Not at hr
    refine le_trans (b := 0) ?_ (mul_nonneg (by norm_num) (sum_nonneg fun _ _ => sq_nonneg _))
    exact sum_nonpos fun k _ => mul_nonpos_of_nonpos_of_nonneg
      (sum_nonpos fun i _ => hr i) (sq_nonneg _)

end Endpoint.Palette
