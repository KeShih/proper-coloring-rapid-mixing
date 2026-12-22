import Endpoint.MultiSignsDef
import Endpoint.DoubleAction

/-! # Pair operators in an arbitrary labelling of an orientation cube

The half-difference projection along a component determines whether its mark
is present. Matching these projections transports every multiplier vanishing
on the empty mask, including the multiplier assigned to one vertex.
-/

open Finset ColoringFiveQuarters Endpoint.Pinning Endpoint.Forest Endpoint.Walsh
open Endpoint.Palette.Separate Endpoint.Palette.Isolated Endpoint.Palette.LeafEnergy
open scoped Classical

namespace Endpoint.Multi.Signs

noncomputable section

variable {I V W : Type*} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V]
  [Fintype W] [DecidableEq W] {N : Multi W} {J : W → Finset ℕ} {a b : ℕ}

local notation "U" => {u // u ∈ Ω (support N) J}

private def ψ (T : Mask I) (t : I → Bool) := row T.val t

private theorem ortho : Ortho (ψ (I := I)) univ := by
  intro i _ j _
  change (∑ x, row i.val x * row j.val x) = _
  rw [Walsh.orthogonal]
  simp [Subtype.val_inj]

private theorem project_bit (f : (I → Bool) → ℝ) (i : I) (t : I → Bool) :
    proj ψ (univ.filter fun T : Mask I => T.val i = true) f t =
      (f t - f (turn i t)) / 2 := by
  have he : extend (id : (I → Bool) → _) = ψ := by
    funext T x
    simp [extend, ψ, sum_filter]
  have h := bit_projection (id : (I → Bool) → _) f i t
  rw [he] at h
  simpa [proj] using h

omit [Fintype V] [DecidableEq I] in
private theorem nonempty_marks (n : I → Finset V) (T : Mask I) :
    (marks n T.val).Nonempty := by
  obtain ⟨i,hi⟩ := T.property
  exact ⟨n i, (mem_marks ..).mpr ⟨i,hi,rfl⟩⟩

omit [Fintype V] in
private theorem model_action (n : I → Finset V) (A : Finset (Finset V) → ℝ) (hA : A ∅ = 0)
    (f : (I → Bool) → ℝ) (t : I → Bool) :
    mix ψ univ (fun T : Mask I => marks n T.val) A f t =
      Identify.action (fun T => A (marks n T)) f t := by
  unfold mix Identify.action total
  rw [← sum_filter_add_sum_filter_not univ (fun T : I → Bool => ∃ i, T i = true)]
  have hz : (∑ T : I → Bool with ¬ ∃ i, T i = true,
      row T t * (A (marks n T) * coeff row f T)) = 0 := by
    refine sum_eq_zero fun T hT => ?_
    have he : marks n T = ∅ := by
      refine eq_empty_iff_forall_notMem.mpr fun d hd => ?_
      obtain ⟨i,hi,_⟩ := (mem_marks ..).mp hd
      exact (mem_filter.mp hT).2 ⟨i,hi⟩
    simp [he,hA]
  rw [hz, add_zero]
  refine sum_bij (fun T _ => T.val) (fun T _ => mem_filter.mpr ⟨mem_univ _,T.property⟩)
    (fun _ _ _ _ h => Subtype.ext h) (fun T h => ⟨⟨T,(mem_filter.mp h).2⟩,mem_univ _,rfl⟩) ?_
  exact fun T _ => by rw [mul_comm (coeff ψ f T)]; rfl

/-- Each bit corresponds to one active component, named by its preimage.
Turning a bit is the flip on that component. -/
structure Model (N : Multi W) (J : W → Finset ℕ) (a b : ℕ)
    (F : Finset W → Finset V) (n : I → Finset V)
    (u : (I → Bool) → ↥(Ω N.support J)) : Prop where
  inj : Function.Injective n
  active : ∀ t D, (∃ d, N.Active J (u t).val a b d ∧ F d = D) ↔ ∃ i, n i = D
  flip : ∀ t i d, F d = n i → ∀ j, (u (turn i t)).val j =
    if j ∈ d then Equiv.swap a b ((u t).val j) else (u t).val j

variable {F : Finset W → Finset V} {n : I → Finset V}
  {u : (I → Bool) → ↥(Ω N.support J)}

omit [Fintype V] in
private theorem Model.projection (m : Model N J a b F n u)
    (hab : a ≠ b) (hpick : Cube.pick a b = a) (hF : Function.Injective F)
    (τ : W → ℕ) (D : Finset V) :
    Intertwine (fun t s => u t = s) ψ (N.rows J τ)
      (univ.filter fun T : Mask I => D ∈ marks n T.val)
      ((N.pairRows J τ {a,b}).filter fun k => D ∈ (N.trees J τ k).image F) := by
  rintro f g hfg t _ rfl
  by_cases hd : ∃ d, F d = D
  · obtain ⟨d,rfl⟩ := hd
    have he : ((N.pairRows J τ {a,b}).filter fun k => F d ∈ (N.trees J τ k).image F) =
        (N.pairRows J τ {a,b}).filter fun k => d ∈ N.trees J τ k :=
      filter_congr fun _ _ => by simp [hF.eq_iff]
    rw [he]
    change _ = N.one J τ {a,b} d g (u t)
    by_cases ha : N.Active J (u t).val a b d
    · obtain ⟨i,hi⟩ := (m.active t (F d)).mp ⟨d,ha,rfl⟩
      have hm : (univ.filter fun T : Mask I => F d ∈ marks n T.val) =
          univ.filter fun T : Mask I => T.val i = true := by
        ext T
        simp [← hi,m.inj.eq_iff]
      obtain ⟨z,hz,ho⟩ := N.present J τ (active_valid hab hpick ha) g (u t) ha
      have hu : u (turn i t) = z :=
        Subtype.ext (funext fun j => (m.flip t i d hi.symm j).trans (hz j).symm)
      rw [hm,project_bit,ho,hfg t _ rfl,hfg _ _ hu]
    · have hm (T : Mask I) : F d ∉ marks n T.val := by
        intro h
        obtain ⟨i,_,hi⟩ := (mem_marks ..).mp h
        obtain ⟨e,he,he'⟩ := (m.active t _).mpr ⟨i,hi⟩
        exact ha (hF he' ▸ he)
      rw [N.one_absent J τ hab hpick g (u t) ha]
      simp [proj,hm]
  · have hg (k : N.Mode J τ) : D ∉ (N.trees J τ k).image F := by
      intro hm
      obtain ⟨d,_,he⟩ := mem_image.mp hm
      exact hd ⟨d,he⟩
    have hm (T : Mask I) : D ∉ marks n T.val := by
      intro h
      obtain ⟨i,_,hi⟩ := (mem_marks ..).mp h
      obtain ⟨e,_,he⟩ := (m.active t _).mpr ⟨i,hi⟩
      exact hd ⟨e,he⟩
    simp [proj,hm,hg]

theorem Model.multiplier (m : Model N J a b F n u)
    (hab : a ≠ b) (hpick : Cube.pick a b = a) (hF : Function.Injective F)
    (τ : W → ℕ) (A : Finset (Finset V) → ℝ) (hA : A ∅ = 0)
    (f : U → ℝ) (t : I → Bool) :
    mix (N.rows J τ) (N.pairRows J τ {a,b}) (fun k => (N.trees J τ k).image F) A f (u t) =
      Identify.action (fun T => A (marks n T)) (fun s => f (u s)) t := by
  rw [← model_action n A hA]
  exact (Palette.LeafEnergy.combine ortho (N.pair_ortho J τ {a,b}) (nonempty_marks n)
    (fun k => (N.trees_nonempty J τ k).image F) (m.projection hab hpick hF τ)
    A (fun s => f (u s)) f (fun _ _ h => congrArg f h) rfl).symm

variable {r : W → ℝ} {w : V → ℝ}

theorem Model.action (m : Model N J a b F n u)
    (hab : a ≠ b) (hpick : Cube.pick a b = a) (hF : Function.Injective F)
    (hmass : ∀ d, (∑ i ∈ F d, w i) = ∑ i ∈ d, r i)
    (τ : W → ℕ) (f : U → ℝ) (t : I → Bool) :
    N.doubleAction J τ r {a,b} f (u t) = Identify.action (rate w n) (fun s => f (u s)) t := by
  rw [← mix_doubleAction, ← mix_factor_image F N J τ hmass]
  exact m.multiplier hab hpick hF τ (factor w) (by simp [factor,chooseMin]) f t

theorem Model.winning (m : Model N J a b F n u)
    (hab : a ≠ b) (hpick : Cube.pick a b = a) (hF : Function.Injective F)
    (hmass : ∀ d, (∑ i ∈ F d, w i) = ∑ i ∈ d, r i) (hr : Palette.Generic r)
    (z : W) (x : V) (hz : ∀ d, x ∈ F d ↔ z ∈ d)
    (τ : W → ℕ) (f : U → ℝ) (t : I → Bool) :
    mix (N.rows J τ) (N.pairRows J τ {a,b}) (N.trees J τ) (selectedRate r z) f (u t) =
      Identify.action (winner w n x) (fun s => f (u s)) t := by
  refine Eq.trans ?_ (m.multiplier hab hpick hF τ (selectedRate w x)
    (by simp [selectedRate,chooseMin]) f t)
  exact sum_congr rfl fun k _ => by
    simp only [selectedRate,image_min_eq F hmass hr (N.trees_nonempty J τ k),hz,
      factor_image F hmass (N.trees_nonempty J τ k)]

end

end Endpoint.Multi.Signs
