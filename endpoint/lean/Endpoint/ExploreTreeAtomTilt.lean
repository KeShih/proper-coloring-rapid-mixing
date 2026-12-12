import Endpoint.ExploreTreeAtomForce
import Endpoint.ExploreTreeAtomPositions

/-! # Charging a discovery test to positions

A position belongs to at most one block. Within that block it forces
a single island hit or a marked singleton. The direct-contact charge
and both user tilts factor across these same coordinates.
-/

namespace Endpoint.Explore.BlockLayout

open Finset Real

noncomputable section

variable {I S B V C : Type*} {U : I → Type*} {P : Finset C} [DecidableEq V]
  (G : BlockLayout I S B) (rows : ∀ i, U i → Finset V) (site : S ↪ V)
  (hdis : ∀ i j, i ≠ j → ∀ z t, Disjoint (rows i z) (rows j t))
  (hsite : ∀ i z b, ∀ s ∈ G.sites b, site s ∉ rows i z)

theorem weight_marked (w : ∀ i, U i → ℝ) (p : S → ℝ) (a : G.Atom U P) :
    G.weight w p a =
      (∏ i : ↥(G.islands a.1), w i (a.2.1 i)) * ∏ s ∈ G.marked a, p s := by
  rw [weight, marked, prod_map, attach_eq_univ, prod_filter]
  rfl

include hdis hsite

/-- Factor a per-user tilt and a possibly nonconstant direct-contact charge. -/
theorem weight_tilt (w : ∀ i, U i → ℝ) (p : S → ℝ) (u : ℝ) (L : V → ℝ)
    (a : G.Atom U P) :
    G.weight (fun i z => w i z * exp (u * (rows i z).card + ∑ v ∈ rows i z, L v))
        (fun s => p s * exp (u + L (site s))) a =
      G.weight w p a * exp (u * (G.positions rows site a).card +
        ∑ v ∈ G.positions rows site a, L v) := by
  rw [weight_marked, weight_marked, prod_mul_distrib, prod_mul_distrib, ← exp_sum, ← exp_sum,
    mul_mul_mul_comm, ← exp_add]
  congr 2
  rw [G.positions_card rows site hdis hsite a, G.positions_sum rows site hdis hsite a L, users,
    sum_add_distrib, sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
  push_cast
  ring

/-- A node pays for the tail tilt and all stages of its own tests.
The further tilt used at small bins is supplied only when needed. -/
def alpha (w : ∀ i, U i → ℝ) (p : S → ℝ) (L : V → ℝ) (a : G.Atom U P) : ℝ :=
  G.weight w p a * 2 ^ (G.positions rows site a).card *
    exp ((∑ v ∈ G.positions rows site a, L v) + 2)

omit hdis hsite in
theorem alpha_nonneg {w : ∀ i, U i → ℝ} {p : S → ℝ}
    (hw : ∀ i z, 0 ≤ w i z) (hp : ∀ s, 0 ≤ p s) (L : V → ℝ) (a : G.Atom U P) :
    0 ≤ G.alpha rows site w p L a :=
  mul_nonneg (mul_nonneg (G.weight_nonneg hw hp a) (by positivity)) (exp_pos _).le

theorem alpha_mul_exp (w : ∀ i, U i → ℝ) (p : S → ℝ) (L : V → ℝ) (a : G.Atom U P) :
    G.alpha rows site w p L a * exp (G.positions rows site a).card =
      exp 2 * G.weight
        (fun i z => w i z * exp ((log 2 + 1) * (rows i z).card + ∑ v ∈ rows i z, L v))
        (fun s => p s * exp (log 2 + 1 + L (site s))) a := by
  rw [G.weight_tilt rows site hdis hsite, alpha, add_mul, one_mul, mul_comm (log 2),
    exp_add, exp_add, exp_add, exp_nat_mul, exp_log (by norm_num : (0 : ℝ) < 2)]
  ring

variable [DecidableEq I] [DecidableEq S] [Fintype B] [∀ i, Fintype (U i)]

/-- A hit determines a unique block identity, even before fixing
the rest of its support. No multiplicity factor is needed. -/
theorem price_hit {w : ∀ i, U i → ℝ} {p : S → ℝ} {r : V → ℝ}
    (h : G.LocalPrices P w p rows site r) (v : V) (hr : 0 ≤ r v) :
    (∑ a : G.Atom U P with v ∈ G.positions rows site a, G.weight w p a) ≤ r v := by
  by_cases hv : ∃ a : G.Atom U P, v ∈ G.positions rows site a
  · obtain ⟨a, ha⟩ := hv
    rw [sum_filter, Fintype.sum_sigma, sum_eq_single_of_mem a.1 (mem_univ _)]
    · rw [← sum_filter]
      rcases (G.mem_positions rows site a v).mp ha with ⟨i, hi⟩ | ⟨s, hs, rfl⟩
      · refine le_trans (le_of_eq ?_) (h.island a.1 i v)
        apply sum_congr _ fun _ _ => rfl
        ext z
        rw [mem_filter, mem_filter, G.mem_positions]
        refine and_congr_right fun _ => ⟨?_, fun hz => .inl ⟨i,hz⟩⟩
        rintro (⟨j,hj⟩ | ⟨t,ht,rfl⟩)
        · have he : j = i := Subtype.ext (by
            by_contra hne
            exact disjoint_left.mp (hdis _ _ hne _ _) hj hi)
          subst j
          exact hj
        exact (hsite _ _ _ _ (G.marked_subset (U := U) (P := P) ⟨a.1,z⟩ ht) hi).elim
      · let t : ↥(G.sites a.1) := ⟨s, G.marked_subset a hs⟩
        refine le_trans (le_of_eq ?_) (h.singleton a.1 t)
        apply sum_congr _ fun _ _ => rfl
        ext z
        rw [mem_filter, mem_filter, G.mem_positions]
        refine and_congr_right fun _ => ⟨?_, fun hz => .inr ⟨s, (G.mem_marked (U := U) (P := P) ⟨a.1,z⟩ t).2 hz, rfl⟩⟩
        rintro (⟨i,hi⟩ | ⟨s',hs',e⟩)
        · exact (hsite _ _ _ _ (G.marked_subset a hs) hi).elim
        obtain rfl := site.injective e
        exact (G.mem_marked (U := U) (P := P) ⟨a.1,z⟩ t).1 hs'
    · intro b _ hb
      refine sum_eq_zero fun z _ => if_neg fun hz => ?_
      exact disjoint_left.mp
        (G.positions_disjoint rows site hdis hsite (a := ⟨b,z⟩) (b := a) hb) hz ha
  · have hn : ∀ a : G.Atom U P, v ∉ G.positions rows site a := fun a h => hv ⟨a, h⟩
    simpa [sum_filter, hn] using hr

theorem alpha_price {w : ∀ i, U i → ℝ} {p : S → ℝ} {L r : V → ℝ}
    (h : G.LocalPrices P
      (fun i z => w i z * exp ((log 2 + 1) * (rows i z).card + ∑ v ∈ rows i z, L v))
      (fun s => p s * exp (log 2 + 1 + L (site s))) rows site (fun v => r v / exp 2))
    (v : V) (hr : 0 ≤ r v) :
    (∑ a : G.Atom U P with v ∈ G.positions rows site a,
      G.alpha rows site w p L a * exp (G.positions rows site a).card) ≤ r v := by
  simp_rw [G.alpha_mul_exp rows site hdis hsite]
  rw [← mul_sum, mul_comm]
  exact (le_div_iff₀ (exp_pos _)).mp
    (G.price_hit rows site hdis hsite h v (div_nonneg hr (exp_pos _).le))

end

end Endpoint.Explore.BlockLayout
