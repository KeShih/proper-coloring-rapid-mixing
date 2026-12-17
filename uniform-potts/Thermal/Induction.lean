import Thermal.SplitPair
open Finset
open Optimal (NoCut phi)
open Optimal.Split (outside)
open Endpoint.Pinning (liveDeg)
noncomputable section
namespace Thermal
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {q : ℕ} {s a b : Finset V} {σ : V → ℕ}
  {r : V → ℝ} {C : Finset V → V → ℝ} {D : V → ℝ} {μ : Mass (V → ℕ)}
  {temp : ℝ} {hB : 0 < temp}
/-- Average a tensorization bound on the fibers obtained by fixing `i`.
The remaining heat-bath observables do not depend on the chosen fiber. -/
lemma average_pinned_entropy {i : V} {f : (V → ℕ) → ℝ} {a : V → ℝ}
    (hf : ∀ x ∈ pin q s σ, 0 ≤ f x)
    (h : ∀ τ ∈ pin q s σ, PinnedAT μ q (s.erase i) τ a) :
    ent μ (pin q s σ) f -
      ent μ (pin q s σ) (given μ (pin q s σ) (fun τ => τ i) f) ≤
      ∑ j ∈ s.erase i, a j * site μ q (pin q s σ) j f := by
  let T := pin q s σ
  let X := fun τ : V → ℕ => τ i
  let expr := fun (j : V) (τ : V → ℕ) => phi (f τ) - phi (P μ q j f τ)
  rw [total_entropy]
  calc
    _ ≤ E μ T (fun τ => ∑ j ∈ s.erase i, a j * given μ T X (expr j) τ) := by
      refine E_mono μ _ fun τ hτ => ?_
      have hτ' := h τ hτ f (by
        rw [← pin_erase hτ i]
        exact fun y hy => hf y (mem_filter.mp hy).1)
      rw [← pin_erase hτ i] at hτ'
      exact hτ'
    _ = ∑ j ∈ s.erase i, E μ T (fun τ => a j * given μ T X (expr j) τ) := by
      exact E_sum μ T (s.erase i) (fun j τ => a j * given μ T X (expr j) τ)
    _ = _ := by
      refine sum_congr rfl fun j _ => ?_
      rw [E_smul, E_given]
      rfl

/-- The induction step for weighted entropy tensorization. Entropic independence
pays for revealing one coordinate. The coefficient inequality pays for the
remaining conditional entropies after averaging over all choices of that site. -/
theorem pinnedAT_step (hEI : EI μ (pin q s σ) s r)
    (_hσ : σ ∈ space V q) (hr : ∀ i ∈ s, 0 ≤ r i) (hR : 1 < ∑ i ∈ s, r i)
    (hdrop : ∀ j ∈ s, ∑ i ∈ s.erase j, r i * C (s.erase i) j ≤
      ((∑ i ∈ s, r i) - 1) * C s j)
    (ih : ∀ i ∈ s, ∀ τ ∈ pin q s σ,
      PinnedAT μ q (s.erase i) τ (C (s.erase i))) :
    PinnedAT μ q s σ (C s) := by
  intro f hf
  let T := pin q s σ
  let e := fun j => site μ q T j f
  let p := fun i : V => ent μ T (given μ T (fun x => x i) f)
  apply le_of_mul_le_mul_left _ (sub_pos.mpr hR)
  calc
    _ ≤ ∑ i ∈ s, r i * (ent μ T f - p i) := by
      simp_rw [mul_sub, sum_sub_distrib, ← sum_mul, sub_mul, one_mul]
      exact sub_le_sub_left (hEI f hf) _
    _ ≤ ∑ i ∈ s, r i * ∑ j ∈ s.erase i, C (s.erase i) j * e j :=
      sum_le_sum fun i hi => mul_le_mul_of_nonneg_left
        (average_pinned_entropy hf (ih i hi)) (hr i hi)
    _ = ∑ j ∈ s, (∑ i ∈ s.erase j, r i * C (s.erase i) j) * e j := by
      simp_rw [mul_sum, ← mul_assoc, sum_mul]
      refine sum_comm' fun i j => ?_
      simp only [mem_erase]
      tauto
    _ ≤ _ := by
      rw [mul_sum]
      refine sum_le_sum fun j hj => ?_
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hdrop j hj) (site_nonneg μ hj hf)


namespace Split

/-- Average the bound on the live part `a` over all exterior colourings. -/
lemma average_part (ha : a ⊆ s) {f : (V → ℕ) → ℝ}
    (hf : ∀ x ∈ pin q s σ, 0 ≤ f x)
    (h : ∀ x ∈ pin q s σ, PinnedAT μ q a x D) :
    let T := pin q s σ
    ent μ T f - ent μ T (given μ T (outside a) f) ≤ ∑ j ∈ a, D j * site μ q T j f := by
  intro T
  let expr (j : V) (x : V → ℕ) := phi (f x) - phi (P μ q j f x)
  calc
    _ = E μ T (fun x => ent μ (T.filter fun y => outside a y = outside a x) f) := by
      change _ = E μ T (fun x => given μ T (outside a) (fun y => phi (f y)) x -
        phi (given μ T (outside a) f x))
      rw [E_sub, E_given, ent, ent, E_given]
      ring
    _ ≤ E μ T (fun x => ∑ j ∈ a, D j * given μ T (outside a) (expr j) x) := by
      refine E_mono μ _ fun x hx => ?_
      have hx' := h x hx f (by
        rw [← pin_fiber ha hx]
        exact fun y hy => hf y (mem_filter.mp hy).1)
      rw [← pin_fiber ha hx] at hx'
      exact hx'
    _ = ∑ j ∈ a, D j * E μ T (given μ T (outside a) (expr j)) :=
      (weighted_mean μ T a D (fun j => given μ T (outside a) (expr j))).symm
    _ = _ := by
      refine sum_congr rfl fun j _ => ?_
      rw [E_given]
      rfl

end Split

/-- When no edge joins two parts of the live set, the tensorization bounds
on their pinned fibres combine with the same site coefficients. -/
theorem pinnedAT_split (hs : s = a ∪ b) (hd : Disjoint a b)
    (hn : ∀ i ∈ a, ∀ j ∈ b, ¬ G.Adj i j)
    (ha : ∀ x ∈ pin q s σ, PinnedAT (law G hB) q a x D)
    (hb : ∀ x ∈ pin q s σ, PinnedAT (law G hB) q b x D) :
    PinnedAT (law G hB) q s σ D := by
  subst s
  intro f hf
  rw [sum_union hd]
  have h₁ := Split.average_part subset_union_left hf ha
  have h₂ := Split.average_part subset_union_right hf hb
  have h₃ := Split.ent_pair hf (Split.mean_pair (q := q) (hB := hB) (σ := σ) hn f)
  refine le_trans ?_ (add_le_add h₁ h₂)
  linarith only [h₃]


/-- Site coefficients may be enlarged on the live set. -/
lemma pinnedAT_mono {D E : V → ℝ} (h : PinnedAT μ q s σ D) (hle : ∀ i ∈ s, D i ≤ E i) :
    PinnedAT μ q s σ E := by
  intro f hf
  exact (h f hf).trans (sum_le_sum fun i hi =>
    mul_le_mul_of_nonneg_right (hle i hi) (site_nonneg μ hi hf))

/-- Weighted entropy projection for every connected set of unpinned vertices. -/
def LocalEI (μ : Mass (V → ℕ)) (G : SimpleGraph V) [DecidableRel G.Adj] (q : ℕ) (c S : ℝ) : Prop :=
  ∀ (s : Finset V) (σ : V → ℕ), σ ∈ space V q → NoCut G s → 1 < s.card →
    ∃ r : V → ℝ, EI μ (pin q s σ) s r ∧
      (∀ i ∈ s, c ≤ r i) ∧ (∀ i ∈ s, 1 - r i ≤ 8 * Real.sqrt ((liveDeg G s i : ℝ) / S))


/-- Above the base size, use weighted deletion on connected live sets and
combine independent parts on disconnected ones. -/
theorem at_of_cost {m : ℕ} {c S B : ℝ} {C : Finset V → V → ℝ}
    (hq : 0 < q) (he : LocalEI (law G hB) G q c S) (hc : 0 < c) (hm : 1 ≤ m)
    (hmono : ∀ {s t : Finset V}, s ⊆ t → ∀ j, C s j ≤ C t j)
    (hbound : ∀ j, C univ j ≤ B)
    (hbase : ∀ (s : Finset V) (σ : V → ℕ), σ ∈ space V q →
      s.card ≤ m → PinnedAT (law G hB) q s σ (C s))
    (hstep : ∀ (s : Finset V), NoCut G s → m < s.card → ∀ r : V → ℝ,
      (∀ i ∈ s, c ≤ r i) → (∀ i ∈ s, 1 - r i ≤ 8 * Real.sqrt ((liveDeg G s i : ℝ) / S)) →
      1 < ∑ i ∈ s, r i ∧ ∀ j ∈ s, ∑ i ∈ s.erase j, r i * C (s.erase i) j ≤
        ((∑ i ∈ s, r i) - 1) * C s j) : AT (law G hB) q B := by
  have hp : ∀ s : Finset V, ∀ σ ∈ space V q, PinnedAT (law G hB) q s σ (C s) := by
    intro s
    induction s using Finset.strongInductionOn with
    | _ s ih =>
      intro σ hσ
      rcases le_or_gt s.card m with hs | hs
      · exact hbase s σ hσ hs
      by_cases hn : NoCut G s
      · obtain ⟨r, hEI, hr, hloss⟩ := he s σ hσ hn (hm.trans_lt hs)
        obtain ⟨hR, hdrop⟩ := hstep s hn hs r hr hloss
        refine pinnedAT_step (C := C) hEI hσ (fun i hi => hc.le.trans (hr i hi)) hR hdrop ?_
        exact fun i hi τ hτ => ih _ (erase_ssubset hi) τ (mem_filter.mp hτ).1
      · unfold NoCut at hn
        push Not at hn
        obtain ⟨a, ha, ⟨i, hi⟩, ⟨j, hj⟩, hsep⟩ := hn
        have hleft : a ⊂ s := ⟨ha, fun h => (mem_sdiff.mp hj).2 (h (mem_sdiff.mp hj).1)⟩
        have hright : s \ a ⊂ s := ⟨sdiff_subset, fun h => (mem_sdiff.mp (h (ha hi))).2 hi⟩
        have part : ∀ t : Finset V, t ⊂ s → ∀ τ ∈ pin q s σ,
            PinnedAT (law G hB) q t τ (C s) := by
          intro t ht τ hτ
          exact pinnedAT_mono (ih t ht τ (mem_filter.mp hτ).1) (fun k _ => hmono ht.1 k)
        exact pinnedAT_split (union_sdiff_of_subset ha).symm disjoint_sdiff hsep
          (part _ hleft) (part _ hright)
  have hσ : (fun _ : V => 0) ∈ space V q :=
    in_space.mpr fun _ => mem_range.mpr hq
  have hu := pinnedAT_mono (E := fun _ => B) (hp univ _ hσ) (fun j _ => hbound j)
  unfold PinnedAT at hu
  rw [pin_univ] at hu
  intro f hf
  rw [mul_sum]
  exact hu f hf

end Thermal
