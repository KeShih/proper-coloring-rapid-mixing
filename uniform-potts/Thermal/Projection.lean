import Thermal.Dom
import Thermal.Induction
import Thermal.Clip
import Thermal.Restricted
import Thermal.Pinned
import Optimal.Params
import Optimal.SqrtDrop
import Optimal.BallDrop

open Finset
open Optimal (NoCut exists_params sqrtCost one_le_sqrtCost sqrtCost_mono sqrtCost_step
  ballCost ballCost_mono le_ballCost ballCost_drop ballCost_le)
open Endpoint.Pinning (liveDeg)
noncomputable section
namespace Thermal
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {q : ℕ} {κ B R : ℝ}

omit [Fintype V] in
private lemma live_pos {s : Finset V} (hn : NoCut G s) (hs : 1 < s.card)
    {i : V} (hi : i ∈ s) : 0 < liveDeg G s i := by
  have hsub : ({i} : Finset V) ⊆ s := singleton_subset_iff.mpr hi
  have hne : (s \ {i}).Nonempty := by
    rw [← card_pos, card_sdiff_of_subset hsub, card_singleton]
    omega
  obtain ⟨a, ha, j, hj, hadj⟩ := hn _ hsub (singleton_nonempty i) hne
  obtain rfl := mem_singleton.mp ha
  exact card_pos.mpr ⟨j, mem_filter.mpr ⟨(mem_sdiff.mp hj).1, hadj⟩⟩


omit [DecidableEq V] in
lemma live_bound (hR : 0 < R) (h : (G.maxDegree : ℝ)/R ≤ 1/κ-1) (s : Finset V) (i : V) :
    (liveDeg G s i : ℝ)/R ≤ 1/κ-1 := by
  refine le_trans (div_le_div_of_nonneg_right (Nat.cast_le.mpr ?_) hR.le) h
  refine le_trans ?_ (G.degree_le_maxDegree i)
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  exact card_le_card fun _ h => (G.mem_neighborFinset _ _).mpr (mem_filter.mp h).2

private lemma ratio_bound {S d : ℝ} (hs : Scale B S R) (hd : 0 ≤ d) :
    (1-B)*d/(S+(1-B)*d) ≤ (d/R) / (1+d/R) := by
  have hR := hs.hR
  have hS := hs.hS
  have hB := sub_nonneg.mpr hs.h1
  rw [show d/R/(1+d/R) = d/(R+d) by field_simp]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith only [mul_le_mul_of_nonneg_right hs.rate hd]

theorem local_ei (hk : 0 < κ) (hk1 : κ < 1) (hscl : Scale B (spare G q B) R)
    (hmax : (G.maxDegree : ℝ)/R ≤ 1/κ-1) :
    LocalEI (law G hscl.hB) G q (κ ^ 2 / 32) R := by
  intro s σ hσ hn hs
  let x := fun i => (liveDeg G s i : ℝ) / R
  have hx (i) (hi : i ∈ s) : 0 < x i :=
    div_pos (Nat.cast_pos.mpr (live_pos hn hs hi)) hscl.hR
  choose! α ρ m M t hclip hρ hlo hhi using fun i (hi : i ∈ s) =>
    exists_params hk hk1 (hx i hi).le (live_bound hscl.hR hmax s i) (hx i hi) le_rfl
  have ha : ∀ i ∈ s, 0 < α i ∧ α i ≤ 1 := fun i hi =>
    ⟨(hclip i hi).ha, (hclip i hi).ha1⟩
  have hr : ∀ i ∈ s, 0 < ρ i ∧ ρ i ≤ 1 := fun i hi =>
    ⟨(hclip i hi).hp, (hclip i hi).hp1⟩
  have hsi := tilt_pinned (ρ := ρ) (G := G) hscl.hB hscl.h1 hscl.hS hσ ha (fun i hi =>
    ⟨(hr i hi).1, (hρ i hi).trans (sub_le_sub_left
      (div_le_div_of_nonneg_right (ratio_bound hscl (Nat.cast_nonneg _)) (ha i hi).1.le) _)⟩)
  have hT := pin_ne hσ s
  have hR := restricted_of_si hT ha hr hsi
  have hP := product_of_clip (m := m) (M := M) (t := t) hT (dom_pinned hscl s hσ) hR hclip
  exact ⟨_, ei_of_product hT (fun i hi => mul_pos (hr i hi).1 (hclip i hi).ht) hP, hlo, hhi⟩

lemma at_one (μ : Mass (V → ℕ)) {s : Finset V} {σ : V → ℕ}
    (hσ : σ ∈ space V q) (hs : s.card ≤ 1) : PinnedAT μ q s σ (fun _ => 1) := by
  intro f _
  rcases s.eq_empty_or_nonempty with h | h
  · subst s
    rw [pin_self hσ]
    simp only [ent,E,Z,sum_singleton,sum_empty,mul_div_cancel_left₀ _ (μ.pos σ).ne',sub_self,le_refl]
  · obtain ⟨i,rfl⟩ := card_eq_one.mp (le_antisymm hs (card_pos.mpr h))
    rw [sum_singleton,one_mul,site_eq μ (mem_singleton_self i)]
    have h := pin_ne hσ {i}
    refine le_of_eq ((E_const μ _ h _).symm.trans ?_)
    exact E_congr _ _ fun x hx => by rw [pin_swap hx]

def fastCost (κ : ℝ) := Real.exp (32 / (κ^2/32) * Real.sqrt (1/κ))

theorem high_scale (hk : 0 < κ) (hk1 : κ < 1) (hq : 0 < q)
    (hscl : Scale B (spare G q B) R) (hmax : (G.maxDegree : ℝ)/R ≤ 1/κ-1)
    (hlarge : (32 / (κ^2/32))^2 ≤ R) :
    AT (law G hscl.hB) q (fastCost κ) := by
  let c := κ ^ 2 / 32
  have hc : 0 < c := by unfold c; positivity
  have hR := hscl.hR
  refine at_of_cost (C := sqrtCost G c R) (m := 1) hq (local_ei hk hk1 hscl hmax) hc le_rfl
      (fun h => sqrtCost_mono G hc hR h) ?_ ?_
      (fun _ _ hs _ hr hl => sqrtCost_step hc hR hlarge hs hr hl)
  · intro j
    apply Real.exp_le_exp.mpr
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact Real.sqrt_le_sqrt ((live_bound hR hmax univ j).trans (by linarith))
  · intro s σ hσ hs
    exact pinnedAT_mono (at_one _ hσ hs) (fun i _ => one_le_sqrtCost G hc s i)

theorem bounded_scale {m Q : ℕ} {A : ℝ}
    (hk : 0 < κ) (hk1 : κ < 1) (hq : 0 < q)
    (hscl : Scale B (spare G q B) R) (hmax : (G.maxDegree : ℝ)/R ≤ 1/κ-1)
    (hm : 1 ≤ m) (hm2 : 2 ≤ (κ^2 / 32) * ((m : ℝ) - 1))
    (hΔ : G.maxDegree ≤ Q) (hA : 0 ≤ A)
    (hbase : ∀ (s : Finset V) (σ : V → ℕ), σ ∈ space V q → s.card ≤ m →
        PinnedAT (law G hscl.hB) q s σ (fun _ => A)) :
    AT (law G hscl.hB) q (A * (2 : ℝ)^((Q + 1)^m)) := by
  have hc : 0 < κ ^ 2 / 32 := by positivity
  refine at_of_cost (C := ballCost G m A) hq (local_ei hk hk1 hscl hmax) hc hm
      (fun h => ballCost_mono G m hA h) ?_ ?_
      (fun _ hn hs _ hr _ => ballCost_drop G hc hm2 hA hn hs hr)
  · intro j
    exact (ballCost_le G m hA univ j).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (by norm_num) (Nat.pow_le_pow_left (Nat.add_le_add_right hΔ 1) m)) hA)
  · intro s σ hσ hs
    exact pinnedAT_mono (hbase s σ hσ hs) (fun i _ => le_ballCost G m hA s i)

end Thermal
