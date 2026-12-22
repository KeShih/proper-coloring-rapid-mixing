import Endpoint.MultiProject
import Endpoint.DoubleBefore

/-! # Pair multipliers under an injective relabeling of active trees -/

open Finset ColoringFiveQuarters Endpoint.Pinning Endpoint.Forest
open Endpoint.Palette.Separate Endpoint.Palette.Isolated Endpoint.Palette.LeafEnergy
open scoped Classical

namespace Endpoint.Multi

noncomputable section

variable {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
  {M : Multi V} {N : Multi W} {L : V → Finset ℕ} {J : W → Finset ℕ}
  {a b : ℕ}

local notation "X" => {x // x ∈ Ω (support M) L}
local notation "U" => {x // x ∈ Ω (support N) J}

lemma active_valid (hab : a ≠ b) (hpick : Cube.pick a b = a) {x : V → ℕ}
    {d : Finset V} (hd : M.Active L x a b d) : Valid L a b := by
  obtain ⟨j, hj⟩ := ((M.active_iff L x a b d).mp hd).1.ne
  obtain ⟨_, ha, hb⟩ := hd.2.1 j hj
  exact ⟨hab, hpick, mem_biUnion.mpr ⟨j, mem_univ _, ha⟩, mem_biUnion.mpr ⟨j, mem_univ _, hb⟩⟩

/-- With no active component the pair projection vanishes, including when
a color has disappeared from all lists in the smaller graph. -/
lemma one_absent (M : Multi V) (L : V → Finset ℕ) (σ : V → ℕ)
    (hab : a ≠ b) (hpick : Cube.pick a b = a) (f : ↥(Ω M.support L) → ℝ)
    (x : ↥(Ω M.support L)) {d : Finset V}
    (hd : ¬ M.Active L x.val a b d) : M.one L σ {a,b} d f x = 0 := by
  by_cases h : Valid L a b
  · exact M.absent L σ h f x hd
  have hempty : M.pairRows L σ {a,b} = ∅ := by
    refine eq_empty_iff_forall_notMem.mpr fun k hk => h ?_
    have hm := (mem_filter.mp hk).2
    have hh := is_home (G := M.support) (L := L) (s := univ) (σ := σ) k.1.1
    have hs : ({a,b} : Finset ℕ) ⊆ univ.biUnion L := by
      rw [← hm]
      exact insert_subset hh.2.2.1 (singleton_subset_iff.mpr hh.2.2.2)
    exact ⟨hab, hpick, hs (by simp), hs (by simp)⟩
  simp [one, proj, hempty]

variable (σ : V → ℕ) (τ : W → ℕ) (F : Finset W → Finset V)

/-- A flip transfers if its component has a matching name or if its flip
does not change the corresponding coloring of the smaller graph. -/
theorem transport_image_or_fixed (hab : a ≠ b) (hpick : Cube.pick a b = a)
    (R : X → U → Prop) (hinj : Function.Injective F)
    (hactive : ∀ x u, R x u → ∀ d, M.Active L x.val a b (F d) ↔ N.Active J u.val a b d)
    (hsurj : ∀ x u, R x u → ∀ d, M.Active L x.val a b d →
      (∃ e, F e = d) ∨ (∀ x' : X,
        (∀ i, x'.val i = if i ∈ d then Equiv.swap a b (x.val i) else x.val i) → R x' u))
    (hflip : ∀ x u (x' : X) (u' : U), R x u → ∀ d,
      (∀ i, x'.val i = if i ∈ F d then Equiv.swap a b (x.val i) else x.val i) →
      (∀ j, u'.val j = if j ∈ d then Equiv.swap a b (u.val j) else u.val j) → R x' u')
    (w : Finset (Finset V) → ℝ) (f : X → ℝ) (g : U → ℝ)
    (hf : ∀ x u, R x u → f x = g u) {x : X} {u : U} (hr : R x u) :
    mix (M.rows L σ) (M.pairRows L σ {a,b}) (M.trees L σ) w f x =
      mix (N.rows J τ) (N.pairRows J τ {a,b}) (fun k => (N.trees J τ k).image F) w g u := by
  refine M.combine L σ N J τ {a,b} (M.trees_nonempty L σ)
    (fun k => (N.trees_nonempty J τ k).image F) ?_ w f g hf hr
  intro D f' g' hfg x' u' hr'
  by_cases h : ∃ d, F d = D
  · obtain ⟨d, rfl⟩ := h
    have he : ((N.pairRows J τ {a,b}).filter fun k => F d ∈ (N.trees J τ k).image F) =
        (N.pairRows J τ {a,b}).filter fun k => d ∈ N.trees J τ k :=
      filter_congr fun _ _ => by simp [hinj.eq_iff]
    rw [he]
    change M.one L σ {a,b} (F d) f' x' = N.one J τ {a,b} d g' u'
    by_cases hd : N.Active J u'.val a b d
    · have hd' := (hactive x' u' hr' d).mpr hd
      obtain ⟨x'', hx'', hx⟩ := M.present L σ (active_valid hab hpick hd') f' x' hd'
      obtain ⟨u'', hu'', hu⟩ := N.present J τ (active_valid hab hpick hd) g' u' hd
      rw [hx, hu, hfg x' u' hr', hfg x'' u'' (hflip x' u' x'' u'' hr' d hx'' hu'')]
    · rw [M.one_absent L σ hab hpick f' x' (mt (hactive x' u' hr' d).mp hd),
        N.one_absent J τ hab hpick g' u' hd]
  · have he (k : N.Mode J τ) : D ∉ (N.trees J τ k).image F := by
      intro hm
      obtain ⟨d, _, hd⟩ := mem_image.mp hm
      exact h ⟨d, hd⟩
    suffices hzero : M.one L σ {a,b} D f' x' = 0 from hzero.trans (by simp [proj, he])
    by_cases hd : M.Active L x'.val a b D
    · obtain ⟨x'', hx'', hx⟩ := M.present L σ (active_valid hab hpick hd) f' x' hd
      have hm := (hsurj x' u' hr' D hd).resolve_left h x'' hx''
      rw [hx, hfg x' u' hr', hfg x'' u' hm, sub_self, zero_div]
    · exact M.one_absent L σ hab hpick f' x' hd

/-- An injective component relabeling transfers every pair multiplier. -/
theorem transport_image (hab : a ≠ b) (hpick : Cube.pick a b = a)
    (R : X → U → Prop) (hinj : Function.Injective F)
    (hactive : ∀ x u, R x u → ∀ d, M.Active L x.val a b (F d) ↔ N.Active J u.val a b d)
    (hsurj : ∀ x u, R x u → ∀ d, M.Active L x.val a b d → ∃ e, F e = d)
    (hflip : ∀ x u (x' : X) (u' : U), R x u → ∀ d,
      (∀ i, x'.val i = if i ∈ F d then Equiv.swap a b (x.val i) else x.val i) →
      (∀ j, u'.val j = if j ∈ d then Equiv.swap a b (u.val j) else u.val j) → R x' u')
    (w : Finset (Finset V) → ℝ) (f : X → ℝ) (g : U → ℝ)
    (hf : ∀ x u, R x u → f x = g u) {x : X} {u : U} (hr : R x u) :
    mix (M.rows L σ) (M.pairRows L σ {a,b}) (M.trees L σ) w f x =
      mix (N.rows J τ) (N.pairRows J τ {a,b}) (fun k => (N.trees J τ k).image F) w g u :=
  transport_image_or_fixed σ τ F hab hpick R hinj hactive
    (fun s t hs d hd => .inl (hsurj s t hs d hd)) hflip w f g hf hr

end

end Endpoint.Multi
