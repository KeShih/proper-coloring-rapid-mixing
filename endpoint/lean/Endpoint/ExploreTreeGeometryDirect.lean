import Endpoint.ExploreTreeGeometrySatellite
import Endpoint.ExploreTreeBudgetGraph

/-! # Direct contacts in a discovery superblock

The full contact price is paid only on neighbors outside the parent block.
The small number of such neighbors bounds the price on island rows. At a
satellite, excluding its primary island leaves few possible island contacts.
-/

namespace Endpoint.Explore

open Finset Geometry

noncomputable section

variable {V : Type*} [DecidableEq V]

/-- Prices of island rows, satellites, other low sites and exceptions.
The set S may include singleton positions outside the core. -/
structure ContactPrices (core Y S T O E : Finset V) (r γ : V → ℝ) (MY MT MO ε : ℝ) :
    Prop where
  cover : core ⊆ Y ∪ S
  single : core ∩ S ⊆ T ∪ O ∪ E
  nonneg : ∀ x ∈ core, 0 ≤ r x
  island : ∀ x ∈ Y, r x ≤ MY
  satellite_price : ∀ x ∈ T, r x ≤ MT / γ x
  other_price : ∀ x ∈ O, r x ≤ MO
  exceptional : ∀ x ∈ E, r x ≤ 1
  lower : ∀ x ∈ T, ε ≤ γ x
  eps : 0 < ε
  my : 0 ≤ MY
  mt : 0 ≤ MT
  mo : 0 ≤ MO

/-- A common upper bound on every direct contact price. -/
def contactCap (MY MT MO ε : ℝ) := max MY (max (MT / ε) (max MO 1))

variable [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

def directCost (core B : Finset V) (q : ℕ) (r : V → ℝ) (v : V) : ℝ :=
  ∑ x ∈ G.neighborFinset v ∩ (core \ B), r x / q

namespace ContactPrices

variable {core Y S T O E : Finset V} {r γ : V → ℝ} {MY MT MO ε R b η ζ g : ℝ}
  (h : ContactPrices core Y S T O E r γ MY MT MO ε) {q : ℕ}

include h

omit [Fintype V] in
theorem upper (x : V) (hx : x ∈ core) : r x ≤ contactCap MY MT MO ε := by
  rcases mem_union.mp (h.cover hx) with hY | hS
  · exact le_max_of_le_left (h.island x hY)
  apply le_max_of_le_right
  rcases mem_union.mp (h.single (mem_inter.mpr ⟨hx,hS⟩)) with ht | he
  · rcases mem_union.mp ht with ht | ho
    · exact le_max_of_le_left ((h.satellite_price x ht).trans
        (div_le_div_of_nonneg_left h.mt h.eps (h.lower x ht)))
    exact le_max_of_le_right (le_max_of_le_left (h.other_price x ho))
  exact le_max_of_le_right (le_max_of_le_right (h.exceptional x he))

omit [Fintype V] in
theorem single_upper (x : V) (hx : x ∈ core ∩ S) : r x ≤ MO + MT / ε + 1 := by
  have ht := div_nonneg h.mt h.eps.le
  rcases mem_union.mp (h.single hx) with ht' | he
  · rcases mem_union.mp ht' with hs | ho
    · have hu := (h.satellite_price x hs).trans
        (div_le_div_of_nonneg_left h.mt h.eps (h.lower x hs))
      linarith only [h.mo,hu]
    linarith only [h.other_price x ho, ht]
  linarith only [h.exceptional x he, h.mo, ht]

theorem cost_nonneg (B : Finset V) (q : ℕ) (v : V) : 0 ≤ directCost G core B q r v :=
  sum_nonneg fun x hx => div_nonneg (h.nonneg x (mem_sdiff.mp (mem_inter.mp hx).2).1)
    (Nat.cast_nonneg q)

omit h [DecidableEq V] [Fintype V] in
private theorem sum_price (A : Finset V) (hq : 0 < q)
    (hr : ∀ x ∈ A, r x ≤ R) (hR : 0 ≤ R)
    {t : ℝ} (hc : (A.card : ℝ) ≤ t * q) : ∑ x ∈ A, r x / q ≤ t * R := by
  rw [← sum_div, div_le_iff₀ (by positivity : 0 < (q:ℝ))]
  refine (sum_le_sum hr).trans ?_
  rw [sum_const, nsmul_eq_mul, mul_right_comm t]
  exact mul_le_mul_of_nonneg_right hc hR

/-- All positions, including an exceptional site, satisfy the degree bound. -/
theorem all (B : Finset V) (v : V) (hq : 0 < q) (hd : Bounded G q)
    (hR : contactCap MY MT MO ε ≤ R) : directCost G core B q r v ≤ R := by
  have hpos : 0 ≤ R := h.my.trans ((le_max_left _ _).trans hR)
  simpa only [one_mul, directCost] using sum_price (G.neighborFinset v ∩ (core \ B)) hq
    (fun x hx => (h.upper x (mem_sdiff.mp (mem_inter.mp hx).2).1).trans hR)
    hpos (t := 1) (by rw [one_mul]; exact hd.row _ _)

/-- The row bound uses ε = η/2 to eliminate the singular satellite price. -/
theorem row (B : Finset V) (v : V) (hq : 0 < q) (he : ε = η/2)
    (hd : degreeIn G Bᶜ v ≤ η*q) :
    directCost G core B q r v ≤ η * (MY + MO + 1) + 2 * MT := by
  have hsub : core \ B ⊆ Bᶜ := fun _ hx => mem_compl.mpr (mem_sdiff.mp hx).2
  have hcard := (degreeIn_mono G hsub v).trans hd
  have hpr (x : V) (hx : x ∈ G.neighborFinset v ∩ (core \ B)) :
      r x ≤ MY + MO + 1 + MT / ε := by
    have hc := (mem_sdiff.mp (mem_inter.mp hx).2).1
    rcases mem_union.mp (h.cover hc) with hY | hS
    · linarith only [h.island x hY, h.mo, div_nonneg h.mt h.eps.le]
    linarith only [h.single_upper x (mem_inter.mpr ⟨hc,hS⟩), h.my]
  have hpos := add_nonneg (add_nonneg (add_nonneg h.my h.mo) zero_le_one)
    (div_nonneg h.mt h.eps.le)
  refine (sum_price _ hq hpr hpos hcard).trans_eq ?_
  have hη : η = 2*ε := by linarith
  rw [hη]
  have hp := h.eps
  field_simp

/-- Separate low-site contacts into singleton neighbors and island rows. -/
private theorem low (B : Finset V) (v : V) (hq : 0 < q)
    (hs : degreeIn G S v ≤ ζ*q) (hd : degreeIn G (core \ B) v ≤ g*q) :
    directCost G core B q r v ≤ g*MY + ζ*(MO + MT/ε + 1) := by
  let A := G.neighborFinset v ∩ (core \ B)
  have h₁ : ((A \ S).card : ℝ) ≤ g*q :=
    (size_mono sdiff_subset).trans hd
  have h₂ : ((A ∩ S).card : ℝ) ≤ ζ*q :=
    (size_mono (inter_subset_inter inter_subset_left (Subset.refl _))).trans hs
  unfold directCost
  rw [← sum_inter_add_sum_sdiff A S, add_comm]
  refine add_le_add (sum_price _ hq ?_ h.my h₁)
    (sum_price _ hq ?_ (add_nonneg (add_nonneg h.mo (div_nonneg h.mt h.eps.le)) zero_le_one) h₂)
  · intro x hx
    obtain ⟨hx,hn⟩ := mem_sdiff.mp hx
    have hc := (mem_sdiff.mp (mem_inter.mp hx).2).1
    exact h.island x ((mem_union.mp (h.cover hc)).resolve_right hn)
  · intro x hx
    obtain ⟨hx,hs'⟩ := mem_inter.mp hx
    exact h.single_upper x (mem_inter.mpr ⟨(mem_sdiff.mp (mem_inter.mp hx).2).1,hs'⟩)

/-- The primary island belongs to B, so its neighbors cannot be tested. -/
theorem satellite (B : Finset V) (v : V) (hq : 0 < q) (hd : Bounded G q)
    (hs : degreeIn G S v ≤ ζ*q) (hprim : (1-g)*q ≤ degreeIn G B v) :
    directCost G core B q r v ≤ g*MY + ζ*(MO + MT/ε + 1) := by
  refine h.low G B v hq hs ?_
  have hsub : core \ B ⊆ Bᶜ := fun _ hx => mem_compl.mpr (mem_sdiff.mp hx).2
  exact (degreeIn_mono G hsub v).trans (by
    linarith only [hd v, degree_split G B v, hprim])

theorem other (B : Finset V) (v : V) (hq : 0 < q) (hd : Bounded G q)
    (hs : degreeIn G S v ≤ ζ*q) :
    directCost G core B q r v ≤ MY + ζ*(MO + MT/ε + 1) := by
  simpa only [one_mul] using h.low G B v hq hs (g := 1) (by rw [one_mul]; exact hd.row _ _)

/-- The whole island pays for the boundary once, regardless of which
satellite brought the exploration into the superblock. -/
theorem total (I : Finset V) (B : V → Finset V) (hq : 0 < q)
    (hI : ∀ v ∈ I, I ⊆ B v)
    (hbd : edges G I Iᶜ ≤ b * (q:ℝ)^2) (hR : contactCap MY MT MO ε ≤ R) :
    (∑ v ∈ I, directCost G core (B v) q r v) / q ≤ b * R := by
  have hpos : 0 ≤ R := h.my.trans ((le_max_left _ _).trans hR)
  have hq' : (0:ℝ) < q := by positivity
  have hv (v : V) (hi : v ∈ I) : directCost G core (B v) q r v ≤
      degreeIn G Iᶜ v * (R/q) := by
    have hsub : core \ B v ⊆ Iᶜ := fun _ hx =>
      mem_compl.mpr fun hz => (mem_sdiff.mp hx).2 (hI v hi hz)
    unfold directCost
    refine (sum_le_sum (g := fun _ => R/q) fun x hx => div_le_div_of_nonneg_right
      ((h.upper x (mem_sdiff.mp (mem_inter.mp hx).2).1).trans hR) hq'.le).trans ?_
    rw [sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (degreeIn_mono G hsub v) (by positivity)
  apply (div_le_iff₀ hq').mpr
  refine (sum_le_sum hv).trans ?_
  rw [← sum_mul]
  exact (mul_le_mul_of_nonneg_right hbd (by positivity : 0 ≤ R/q)).trans_eq (by field_simp)

end ContactPrices

end

end Endpoint.Explore
