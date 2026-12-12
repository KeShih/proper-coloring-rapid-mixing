import Endpoint.MultiWalsh
import Endpoint.LeafEnergySpectrum

/-! # Pair projections on the multigraph orientation cubes

Within a fixed pair, the support cube and the frozen signs are both
determined by the coloring. The remaining Walsh bits are exactly the
components on which the multigraph admits an inversion.
-/

open Finset ColoringFiveQuarters Endpoint.Pinning Endpoint.Forest
open Endpoint.Palette.Separate Endpoint.Palette.Isolated
open scoped Classical

namespace Endpoint.Multi

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] {M : Multi V}
  {L : V → Finset ℕ} {σ : V → ℕ}

def pair (k : M.Mode L σ) : Finset ℕ := {k.1.1.val.2.1,k.1.1.val.2.2}

lemma join_injective (j : M.SupportCube L σ) {z z' : M.Frozen L σ j → Bool}
    {t u : M.Live L σ j → Bool}
    (h : lift (M := M) (L := L) (σ := σ) ⟨j,z⟩ t = lift ⟨j,z'⟩ u) :
    (z,t) = (z',u) := by
  apply (split j).symm.injective
  apply Palette.injective_lift j
  have he := congrArg Subtype.val h
  exact Subtype.ext he

lemma slice_injective (j : M.Slice L σ) : Function.Injective (lift j) := by
  obtain ⟨j,z⟩ := j
  intro t u h
  exact congrArg Prod.snd (join_injective j h)

lemma same_slice {j k : M.Slice L σ} {t : M.Direction L σ j → Bool}
    {u : M.Direction L σ k → Bool}
    (hp : ({j.1.val.2.1,j.1.val.2.2} : Finset ℕ) = {k.1.val.2.1,k.1.val.2.2})
    (h : lift j t = lift k u) : j = k := by
  obtain ⟨j,z⟩ := j
  obtain ⟨k,z'⟩ := k
  have he : j = k := Palette.same_cube (j := j) (l := k)
    (t := join ⟨j,z⟩ t) (u := join ⟨k,z'⟩ u) hp (congrArg Subtype.val h)
  subst k
  exact congrArg (fun a => (⟨j,a⟩ : M.Slice L σ)) (congrArg Prod.fst (join_injective j h))

variable (M L σ)

def pairRows (p : Finset ℕ) : Finset (M.Mode L σ) := univ.filter fun k => pair k = p

def one (p : Finset ℕ) (d : Finset V) (f : ↥(Ω M.support L) → ℝ) :=
  proj (M.rows L σ) ((M.pairRows L σ p).filter fun k => d ∈ M.trees L σ k) f

theorem orthogonal {k l : M.Mode L σ} (hp : pair k = pair l) :
    (∑ x, M.rows L σ k x * M.rows L σ l x) =
      if k = l then (1 : ℝ) else 0 := by
  obtain ⟨j,T⟩ := k
  obtain ⟨m,U⟩ := l
  change coeff (Walsh.extend (lift j)) (Walsh.extend (lift m) U) T = _
  rw [Walsh.coeff_extend]
  by_cases h : j = m
  · subst m
    have hh (x : M.Direction L σ j → Bool) :
        Walsh.extend (lift j) U (lift j x) = Walsh.row U.val x := by
      simp [Walsh.extend, (slice_injective j).eq_iff, sum_filter]
    unfold coeff
    simp_rw [hh]
    rw [Walsh.orthogonal]
    simp [Subtype.val_inj]
  · have hh (x : M.Direction L σ j → Bool) :
        Walsh.extend (lift m) U (lift j x) = 0 := by
      apply sum_eq_zero
      intro y hy
      exact (h (same_slice hp (mem_filter.mp hy).2.symm)).elim
    have hn : (⟨j,T⟩ : M.Mode L σ) ≠ ⟨m,U⟩ := fun e => h (congrArg Sigma.fst e)
    simp only [coeff, hh, mul_zero, sum_const_zero, if_neg hn]

variable {a b : ℕ} {d : Finset V}

lemma find_slice (ha : Valid L a b) (x : ↥(Ω M.support L)) :
    ∃ j : M.Slice L σ, j.1.val.2.1 = a ∧ j.1.val.2.2 = b ∧
      ∃ t, lift j t = x := by
  let X : ↥(pinned M.support L univ σ) :=
    ⟨x.val,mem_filter.mpr ⟨x.property,fun i hi => (hi (mem_univ i)).elim⟩⟩
  let j := home ha X
  obtain ⟨t,ht⟩ := home_hit ha X
  refine ⟨⟨j,(split j t).1⟩,rfl,rfl,(split j t).2,Subtype.ext ?_⟩
  change Cube.orient ((split j).symm (split j t)) = X.val
  rw [Equiv.symm_apply_apply]
  exact ht

lemma slice_one (j : M.Slice L σ) (t : M.Direction L σ j → Bool)
    (d : Finset V) (f : ↥(Ω M.support L) → ℝ) :
    M.one L σ {j.1.val.2.1,j.1.val.2.2} d f (lift j t) =
      ∑ m : Walsh.Mask (M.Direction L σ j) with d ∈ Walsh.marked (M.name L σ j) m,
        Walsh.extend (lift j) m (lift j t) * coeff (Walsh.extend (lift j)) f m := by
  unfold one proj pairRows
  rw [sum_filter, sum_filter, Fintype.sum_sigma]
  refine Eq.trans (sum_eq_single j ?hzero ?hout) ?hmain
  case hmain =>
    rw [sum_filter]
    refine sum_congr rfl fun m _ => ?_
    rw [if_pos (show pair (M := M) (L := L) (σ := σ) ⟨j,m⟩ =
      {j.1.val.2.1,j.1.val.2.2} from rfl)]
    rfl
  case hzero =>
    intro k _ hk
    refine sum_eq_zero fun m _ => ?_
    split_ifs with hp hd
    · have he : M.rows L σ ⟨k,m⟩ (lift j t) = 0 := by
        apply sum_eq_zero
        intro u hu
        exact (hk (same_slice hp (mem_filter.mp hu).2)).elim
      rw [he, zero_mul]
    · rfl
    · rfl
  case hout => exact fun h => (h (mem_univ _)).elim

theorem absent (ha : Valid L a b) (f : ↥(Ω M.support L) → ℝ) (x : ↥(Ω M.support L))
    (hd : ¬ M.Active L x.val a b d) : M.one L σ {a,b} d f x = 0 := by
  obtain ⟨j,rfl,rfl,t,rfl⟩ := M.find_slice L σ ha x
  rw [slice_one]
  refine sum_eq_zero fun m hm => ?_
  obtain ⟨i,_,hi⟩ := mem_map.mp (mem_filter.mp hm).2
  exact (hd ((active_lift_iff j t d).mpr ⟨i,hi⟩)).elim

theorem present (ha : Valid L a b) (f : ↥(Ω M.support L) → ℝ) (x : ↥(Ω M.support L))
    (hd : M.Active L x.val a b d) :
    ∃ y : ↥(Ω M.support L),
      (∀ i, y.val i = if i ∈ d then Equiv.swap a b (x.val i) else x.val i) ∧
      M.one L σ {a,b} d f x = (f x - f y) / 2 := by
  obtain ⟨j,rfl,rfl,t,rfl⟩ := M.find_slice L σ ha x
  obtain ⟨D,rfl⟩ := (active_lift_iff j t d).mp hd
  let u := Function.update t D (!t D)
  refine ⟨lift j u, ?_, ?_⟩
  · intro i
    change Cube.orient (join j u) i = _
    rw [show join j u = _ from join_toggle j t D]
    by_cases hi : i ∈ D.val.val
    · rw [if_pos hi]
      rcases Cube.on_toggle (join j t) D.val hi with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
      · exact h₂.trans ((Equiv.swap_apply_left _ _).symm.trans
          (congrArg (Equiv.swap _ _) h₁.symm))
      · exact h₂.trans ((Equiv.swap_apply_right _ _).symm.trans
          (congrArg (Equiv.swap _ _) h₁.symm))
    · rw [if_neg hi]
      by_contra hn
      have h : i ∈ changed univ (Cube.orient (join j t))
          (Cube.orient (Cube.toggle (join j t) D.val)) :=
        mem_filter.mpr ⟨mem_univ _, Ne.symm hn⟩
      rw [Cube.change_toggle ha.1 (join j t) D.val] at h
      exact hi h
  · rw [slice_one]
    have hfilter : (univ.filter fun m : Walsh.Mask (M.Direction L σ j) =>
        D.val.val ∈ Walsh.marked (M.name L σ j) m) =
        univ.filter fun m : Walsh.Mask (M.Direction L σ j) => m.val D = true := by
      change (univ.filter fun m : Walsh.Mask (M.Direction L σ j) =>
        M.name L σ j D ∈ Walsh.marked (M.name L σ j) m) = _
      ext m
      simp [Walsh.marked]
    rw [hfilter, Walsh.bit_projection]
    refine Eq.trans (sum_eq_single t ?hzero ?hout) ?hmain
    case hmain =>
      rw [if_pos rfl]
      rfl
    case hzero =>
      intro z _ hz
      exact if_neg (fun h => hz (slice_injective j h))
    case hout => simp

open Endpoint.Palette.LeafEnergy

theorem pair_ortho (p : Finset ℕ) : Ortho (M.rows L σ) (M.pairRows L σ p) :=
  fun _ hi _ hj => M.orthogonal L σ ((mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm)

theorem active_at {k : M.Mode L σ} {x : ↥(Ω M.support L)}
    (hx : M.rows L σ k x ≠ 0) (hd : d ∈ M.trees L σ k) :
    M.Active L x.val k.1.1.val.2.1 k.1.1.val.2.2 d := by
  obtain ⟨t,ht,_⟩ := exists_ne_zero_of_sum_ne_zero hx
  rw [← (mem_filter.mp ht).2]
  exact M.mark_active L σ k hd t

/-- Compare two pair operators after matching their component projections.
The two graphs may have different vertex sets. The marks record their
common component labels after contraction. -/
theorem combine {V' D : Type*} [Fintype V'] [DecidableEq V'] [Fintype D] [DecidableEq D]
    (N : Multi V') (L' : V' → Finset ℕ) (σ' : V' → ℕ) (p : Finset ℕ)
    {R : ↥(Ω M.support L) → ↥(Ω N.support L') → Prop}
    {m : M.Mode L σ → Finset D} {n : N.Mode L' σ' → Finset D}
    (hm : ∀ k, (m k).Nonempty) (hn : ∀ k, (n k).Nonempty)
    (h : ∀ d, Intertwine R (M.rows L σ) (N.rows L' σ')
      ((M.pairRows L σ p).filter fun k => d ∈ m k)
      ((N.pairRows L' σ' p).filter fun k => d ∈ n k))
    (w : Finset D → ℝ) (f : ↥(Ω M.support L) → ℝ) (g : ↥(Ω N.support L') → ℝ)
    (hf : ∀ x y, R x y → f x = g y)
    {x : ↥(Ω M.support L)} {y : ↥(Ω N.support L')} (hr : R x y) :
    mix (M.rows L σ) (M.pairRows L σ p) m w f x =
      mix (N.rows L' σ') (N.pairRows L' σ' p) n w g y :=
  Palette.LeafEnergy.combine (M.pair_ortho L σ p) (N.pair_ortho L' σ' p)
    hm hn h w f g hf hr

end
end Endpoint.Multi
