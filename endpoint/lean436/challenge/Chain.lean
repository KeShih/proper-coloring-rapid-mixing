import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Finset.Pi
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! # Challenge for the two-spare-color heat bath

The problem imports only Mathlib. It fixes the state space, transition rule,
total variation distance, gap convention and order of all quantifiers. The
auxiliary nonemptiness proof is by greedy coloring.
-/

open scoped BigOperators
open Finset

namespace ColoringFiveQuarters

section Averages

variable {α : Type*}

noncomputable def finE (S : Finset α) (f : α → ℝ) : ℝ :=
  (∑ x ∈ S, f x) / (S.card : ℝ)

noncomputable def finInner (S : Finset α) (f g : α → ℝ) : ℝ :=
  finE S (fun x => f x * g x)

noncomputable def finNormSq (S : Finset α) (f : α → ℝ) : ℝ :=
  finInner S f f

noncomputable def finVar (S : Finset α) (f : α → ℝ) : ℝ :=
  finNormSq S (fun x => f x - finE S f)

end Averages

section Colorings

variable {V C : Type*} [Fintype V] [DecidableEq V] [DecidableEq C]

/-- All assignments in the allowed lists with distinct colors across every edge. -/
def Ω (G : SimpleGraph V) [DecidableRel G.Adj] (L : V → Finset C) : Finset (V → C) :=
  (Fintype.piFinset L).filter (fun σ => ∀ u v, G.Adj u v → σ u ≠ σ v)

/-- The current color remains available at a proper coloring. -/
def avail (G : SimpleGraph V) [DecidableRel G.Adj] (L : V → Finset C)
    (σ : V → C) (v : V) : Finset C :=
  (L v).filter (fun c => ∀ u, G.Adj v u → σ u ≠ c)

def availCard (G : SimpleGraph V) [DecidableRel G.Adj] (L : V → Finset C)
    (σ : V → C) (v : V) : ℕ :=
  (avail G L σ v).card

noncomputable def pInv (G : SimpleGraph V) [DecidableRel G.Adj] (L : V → Finset C)
    (σ : V → C) (v : V) : ℝ :=
  1 / (availCard G L σ v : ℝ)

def recolor (σ : V → C) (v : V) (c : C) : V → C :=
  Function.update σ v c

/-- The chosen vertex is uniform, then the new color is uniform among legal colors. -/
noncomputable def siteHeatBathKernel (G : SimpleGraph V) [DecidableRel G.Adj]
    (L : V → Finset C) (v : V) (σ τ : V → C) : ℝ :=
  if τ v ∈ avail G L σ v ∧ recolor σ v (τ v) = τ then pInv G L σ v else 0

noncomputable def heatBathKernel (G : SimpleGraph V) [DecidableRel G.Adj]
    (L : V → Finset C) (σ τ : V → C) : ℝ :=
  (∑ v : V, siteHeatBathKernel G L v σ τ) / (Fintype.card V : ℝ)

def unifList (q : ℕ) : V → Finset ℕ := fun _ => Finset.range q

/-- Greedy extension gives a proper coloring, so the finite maximum is defined. -/
lemma Ω_nonempty {G : SimpleGraph V} [DecidableRel G.Adj] {L : V → Finset C}
    (hL : ∀ v, G.degree v + 2 ≤ (L v).card) :
    (Ω G L).Nonempty := by
  have initial (v : V) : (L v).Nonempty :=
    Finset.card_pos.mp (lt_of_lt_of_le (Nat.succ_pos _) (hL v))
  have partialColor (s : Finset V) :
      ∃ σ : V → C, (∀ v, σ v ∈ L v) ∧
        ∀ u ∈ s, ∀ v ∈ s, G.Adj u v → σ u ≠ σ v := by
    induction s using Finset.induction_on with
    | empty => exact ⟨fun v => (initial v).choose, fun v => (initial v).choose_spec, by simp⟩
    | @insert w s hw ih =>
      obtain ⟨σ, hσ, hproper⟩ := ih
      have lt : ((G.neighborFinset w).image σ).card < (L w).card := by
        apply lt_of_le_of_lt Finset.card_image_le
        rw [SimpleGraph.card_neighborFinset_eq_degree]
        exact lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide)) (hL w)
      obtain ⟨c, hc, hforbid⟩ := Finset.exists_mem_notMem_of_card_lt_card lt
      have avoid (v : V) (hv : G.Adj w v) : σ v ≠ c := by
        intro he
        exact hforbid (Finset.mem_image.mpr ⟨v, (G.mem_neighborFinset w v).mpr hv, he⟩)
      refine ⟨Function.update σ w c, ?_, ?_⟩
      · intro v
        by_cases h : v = w
        · subst v
          simpa using hc
        · simpa [h] using hσ v
      · intro u hu v hv hadj
        rcases Finset.mem_insert.mp hu with rfl | hu
        · simpa [hadj.ne.symm] using (avoid v hadj).symm
        rcases Finset.mem_insert.mp hv with rfl | hv
        · simpa [hadj.ne] using avoid u hadj.symm
        have hu' : u ≠ w := fun h => hw (h ▸ hu)
        have hv' : v ≠ w := fun h => hw (h ▸ hv)
        simpa [hu', hv'] using hproper u hu v hv hadj
  obtain ⟨σ, hσ, hproper⟩ := partialColor Finset.univ
  exact ⟨σ, Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr hσ,
    fun u v => hproper u (mem_univ _) v (mem_univ _)⟩⟩

end Colorings

section Chains

variable {α : Type*} [DecidableEq α]

noncomputable def markovApply (Ω₀ : Finset α) (M : α → α → ℝ) (f : α → ℝ) (x : α) : ℝ :=
  ∑ y ∈ Ω₀, M x y * f y

noncomputable def markovPow (Ω₀ : Finset α) (M : α → α → ℝ) : ℕ → α → α → ℝ
  | 0, x, y => if x = y then 1 else 0
  | t + 1, x, y => ∑ z ∈ Ω₀, M x z * markovPow Ω₀ M t z y

noncomputable def tvDist (Ω₀ : Finset α) (p : α → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ y ∈ Ω₀, |p y - (1 : ℝ) / (Ω₀.card : ℝ)|

structure IsRevPSDChain (Ω₀ : Finset α) (M : α → α → ℝ) : Prop where
  nonneg : ∀ x ∈ Ω₀, ∀ y ∈ Ω₀, 0 ≤ M x y
  row_sum : ∀ x ∈ Ω₀, ∑ y ∈ Ω₀, M x y = 1
  symm : ∀ x ∈ Ω₀, ∀ y ∈ Ω₀, M x y = M y x
  psd : ∀ f : α → ℝ, 0 ≤ finInner Ω₀ f (markovApply Ω₀ M f)

def HasChainGap (Ω₀ : Finset α) (M : α → α → ℝ) (γ : ℝ) : Prop :=
  ∀ f : α → ℝ, γ * finVar Ω₀ f ≤ finInner Ω₀ f (fun x => f x - markovApply Ω₀ M f x)

end Chains

end ColoringFiveQuarters

