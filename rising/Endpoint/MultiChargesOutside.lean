import Endpoint.MultiSignsGraph
import Endpoint.DoublePull
import Endpoint.DoubleFactors
import Endpoint.DoublePassiveMix
import Endpoint.LeafEnergyCost
import Endpoint.MultiParallelSigns

/-! # Pair energy away from a merged or pinned vertex -/

open Finset ColoringFiveQuarters Endpoint.Pinning Endpoint.Palette.LeafEnergy
open scoped Classical

namespace Endpoint.Multi

section

variable {V : Type*} [Fintype V] [DecidableEq V] {M : Multi V} {x y : V}
    (h : x ≠ y) (hxy : ¬ M.support.Adj x y) (L : V → Finset ℕ)
    (σ : V → ℕ) (τ : {i : V // i ≠ y} → ℕ) {p : Finset ℕ}

local notation "Z" => {i : V // i ≠ y}
local notation "z₀" => (Subtype.mk x h : Z)
local notation "N" => (M.contract h hxy)
local notation "K" => (contractList h L)
local notation "X" => {s // s ∈ Ω M.support L}
local notation "A" => {t // t ∈ Ω (support N) K}

private theorem outside_mix_pair {a b : ℕ} (hab : a ≠ b) (hpick : Cube.pick a b = a)
    (w : Finset (Finset V) → ℝ) (g : (V → ℕ) → ℝ) (t : A)
    (ht : t.val z₀ ∉ ({a,b} : Finset ℕ)) :
    mix (M.rows L σ) (M.pairRows L σ {a,b}) (M.trees L σ) w
      (fun s => g s.val) (contractPull h hxy L t) =
    mix ((N).rows K τ) ((N).pairRows K τ {a,b})
      (fun k => ((N).trees K τ k).image (expand h)) w (fun u => g (u.val ∘ merge h)) t := by
  let R : X → A → Prop := fun s u =>
    s.val = u.val ∘ merge h ∧ u.val z₀ ∉ ({a,b} : Finset ℕ)
  refine transport_image σ τ (expand h) hab hpick R (expand_injective h) ?_ ?_ ?_ w _ _
    (fun s u hr => congrArg g hr.1) ⟨rfl, ht⟩
  · intro s u hr d
    rw [hr.1]
    by_cases hz : z₀ ∈ d
    · have hx : x ∈ expand h d := by simpa using hz
      constructor
      · intro ha
        exact (hr.2 (by simpa using (ha.2.1 x hx).1)).elim
      · intro ha
        exact (hr.2 (by simpa using (ha.2.1 z₀ hz).1)).elim
    exact (active_away h hxy u.val a b d hz).symm
  · intro s u hr d hd
    have hx : x ∉ d := fun hd' => hr.2 (by simpa [hr.1] using (hd.2.1 x hd').1)
    have hy : y ∉ d := fun hd' => hr.2 (by simpa [hr.1] using (hd.2.1 y hd').1)
    refine ⟨d.subtype (· ≠ y), ?_⟩
    ext i
    by_cases hi : i = y
    · subst i
      simp [hx, hy]
    · simp [merge, hi]
  · intro s u s' u' hr d hs hu
    constructor
    · funext i
      simp only [hs i, mem_expand, hr.1, Function.comp_apply, hu (merge h i)]
    · exact mt (flip_mem_pair hu z₀).mp hr.2

/-- Outside the pair, expansion identifies every marked component on both sides. -/
theorem contract_outside_mix (hp : p.card = 2) (w : Finset (Finset V) → ℝ)
    (g : (V → ℕ) → ℝ) (t : A) (ht : t.val z₀ ∉ p) :
    mix (M.rows L σ) (M.pairRows L σ p) (M.trees L σ) w
      (fun s => g s.val) (contractPull h hxy L t) =
    mix ((N).rows K τ) ((N).pairRows K τ p)
      (fun k => ((N).trees K τ k).image (expand h)) w (fun u => g (u.val ∘ merge h)) t := by
  obtain ⟨a,b,hab,rfl⟩ := card_eq_two.mp hp
  rcases Cube.pick_mem a b with h₁ | h₂
  · exact outside_mix_pair h hxy L σ τ hab h₁ w g t ht
  · rw [pair_comm a b] at ht ⊢
    exact outside_mix_pair h hxy L σ τ hab.symm ((Cube.pick_comm b a).trans h₂) w g t ht

private theorem min_avoids (M : Multi V) (L : V → Finset ℕ) (σ : V → ℕ)
    (r : V → ℝ) {k : M.Mode L σ} {s : ↥(Ω M.support L)} {i : V}
    (hk : k ∈ M.pairRows L σ p) (hs : M.rows L σ k s ≠ 0) (hi : s.val i ∉ p) :
    i ∉ chooseMin r (M.trees L σ k) := by
  intro hmem
  have hu := M.active_at L σ hs (choose_spec r (M.trees_nonempty L σ k)).1
  apply hi
  rw [← (mem_filter.mp hk).2]
  simpa [pair] using (hu.2.1 i hmem).1

private theorem clean_expand (r : V → ℝ) (hr : Palette.Generic (contractMass h r))
    {F : Finset (Finset Z)} (hF : F.Nonempty) (hn : z₀ ∉ chooseMin (contractMass h r) F) :
    clean r (M.spare L) (F.image (expand h)) =
    clean (contractMass h r) ((N).spare K) F := by
  have hm (d : Finset Z) : (∑ i ∈ expand h d, r i) = ∑ i ∈ d, contractMass h r i :=
    (sum_contractMass h r d).symm
  unfold clean
  rw [image_min_eq (expand h) hm hr hF, factor_image (expand h) hm hF, ← sum_contractMass]
  refine congrArg (· * _) (sum_congr rfl fun i hi => ?_)
  have hix : i.val ≠ x := fun he => hn ((show i = z₀ from Subtype.ext he) ▸ hi)
  rw [contractMass_eq, spare_contract, if_neg hix, if_neg hix]

/-- The only change in spare occurs at the merged site. On this part of the
coloring space that site lies outside all marked trees. -/
theorem contract_outside_clean (hp : p.card = 2) (r : V → ℝ)
    (hr : Palette.Generic (contractMass h r))
    (g : (V → ℕ) → ℝ) (t : A) (ht : t.val z₀ ∉ p) :
    mix (M.rows L σ) (M.pairRows L σ p) (M.trees L σ) (clean r (M.spare L))
      (fun s => g s.val) (contractPull h hxy L t) =
    mix ((N).rows K τ) ((N).pairRows K τ p) ((N).trees K τ)
      (clean (contractMass h r) ((N).spare K)) (fun u => g (u.val ∘ merge h)) t := by
  refine (contract_outside_mix h hxy L σ τ hp (clean r (M.spare L)) g t ht).trans ?_
  unfold mix
  refine sum_congr rfl fun k hk => ?_
  by_cases hz : (N).rows K τ k t = 0
  · simp [hz]
  have hn := min_avoids N K τ (contractMass h r) hk hz ht
  rw [clean_expand h hxy L r hr ((N).trees_nonempty K τ k) hn]

end

variable {V : Type*} [Fintype V] [DecidableEq V] (M : Multi V)
    (L : V → Finset ℕ) (σ : V → ℕ) (r : V → ℝ) (x : V) {p : Finset ℕ}

local notation "J" a => Function.update L x (singleton a : Finset ℕ)

private theorem clean_pin (a : ℕ)
    {F : Finset (Finset V)} (hn : x ∉ chooseMin r F) :
    clean r (M.spare (J a)) F = clean r (M.spare L) F := by
  unfold clean
  refine congrArg (· * _) (sum_congr rfl fun i hi => ?_)
  have hix : i ≠ x := fun he => hn (he ▸ hi)
  simp only [spare, Function.update_of_ne hix]

/-- Fixing a color outside the pair preserves the energy multiplier at the
corresponding coloring, since the pinned site is never marked. -/
theorem pin_outside_clean (g : (V → ℕ) → ℝ) (hp : p.card = 2)
    (a : ↥(L x)) (ha : a.val ∉ p) (t : ↥(Ω M.support (J a.val))) :
    mix (M.rows (J a.val) σ) (M.pairRows (J a.val) σ p) (M.trees (J a.val) σ)
      (clean r (M.spare (J a.val))) (fun z => g z.val) t =
    mix (M.rows L σ) (M.pairRows L σ p) (M.trees L σ) (clean r (M.spare L))
      (fun s => g s.val) (pinPull (M := M) x L a.property t) := by
  refine Eq.trans ?_ (M.pin_mix_outside L σ x g hp a ha t (clean r (M.spare L)))
  have ht : t.val x ∉ p := by
    rw [pin_value (M := M) x L t]
    exact ha
  unfold mix
  refine sum_congr rfl fun k hk => ?_
  by_cases hz : M.rows (J a.val) σ k t = 0
  · simp [hz]
  have hn := min_avoids M (J a.val) σ r hk hz ht
  rw [clean_pin M L r x a.val hn]

end Endpoint.Multi
