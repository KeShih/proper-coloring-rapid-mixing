import Endpoint.SectorInduct
import Endpoint.TreeColors
import Endpoint.RootListsConnectivity

/-! # Root tree bound with singleton lists

Pin the sites whose lists have size at most one. The state space and all
tree inversions stay unchanged. Each remaining spare can only increase,
so the residual tree bound implies the bound with the original denominators.
-/

open Finset ColoringFiveQuarters Endpoint.Pinning Endpoint.Forest

namespace Endpoint.Palette

universe u

private lemma span_constant {K S : Type*} [Fintype K] [Fintype S] {ψ : K → S → ℝ}
    (hker : ∀ r : S → ℝ, coeff ψ r = 0 → ∃ c, ∀ i, r i = c)
    (g : S → ℝ) (hg : ∑ i, g i = 0) : ∃ x, total ψ x = g := by
  obtain ⟨y, x, he, hy⟩ := exists_boundary (fun i k => ψ k i)
    (fun _ => 1) g (fun _ => zero_le_one)
  have hx : total ψ x = y := funext fun i => by simpa [coeff, total] using (hy i).symm
  let r := fun i => y i - g i
  have hr : coeff ψ r = 0 := by
    funext k
    simp only [r, coeff, mul_sub, sum_sub_distrib, Pi.zero_apply]
    exact sub_eq_zero.mpr (congrFun he k)
  obtain ⟨c, hc⟩ := hker r hr
  have hr₁ : ∑ i, y i * r i = 0 := by rw [← hx, ← pairing, hr]; simp
  have hr₂ : ∑ i, g i * r i = 0 := by simp_rw [hc, ← sum_mul, hg, zero_mul]
  have hz : ∑ i, r i ^ 2 = 0 := by
    calc
      _ = ∑ i, (y i * r i - g i * r i) := sum_congr rfl fun i _ => by rw [← sub_mul, sq]
      _ = 0 := by rw [sum_sub_distrib, hr₁, hr₂, sub_zero]
  refine ⟨x, hx.trans (funext fun i => sub_eq_zero.mp ?_)⟩
  exact sq_eq_zero_iff.mp ((sum_eq_zero_iff_of_nonneg
    (fun i _ => sq_nonneg (r i))).mp hz i (mem_univ i))

variable {V : Type u} [Fintype V] [DecidableEq V]
  (G : SimpleGraph V) [DecidableRel G.Adj] (L : V → Finset ℕ)
  (s : Finset V) (σ : V → ℕ)

private theorem list_spare_le (i : V) :
    ((L i).card : ℝ) - G.degree i ≤ spare G L s σ i := by
  have hn : G.neighborFinset i ∩ s = s.filter (G.Adj i) := by ext; simp [and_comm]
  have hc := card_sdiff_add_card_inter (G.neighborFinset i) s
  rw [hn, SimpleGraph.card_neighborFinset_eq_degree] at hc
  have hi : ((G.neighborFinset i \ s).image σ).card ≤ (G.neighborFinset i \ s).card :=
    card_image_le
  have hb := le_card_sdiff ((G.neighborFinset i \ s).image σ) (L i)
  rw [spare]
  unfold Pinning.residual liveDeg
  have h : ((L i).card : ℝ) + (s.filter (G.Adj i)).card ≤
      (L i \ ((G.neighborFinset i \ s).image σ)).card + (G.degree i : ℝ) := by
    exact_mod_cast (by omega : (L i).card + (s.filter (G.Adj i)).card ≤
      (L i \ ((G.neighborFinset i \ s).image σ)).card + G.degree i)
  linarith only [h]

private theorem root_span (hL : ∀ i, (L i).card ≤ 1 ∨ G.degree i + 2 ≤ (L i).card)
    (hσ : σ ∈ Ω G L) (g : ↥(pinned G L s σ) → ℝ) (hg : ∑ i, g i = 0) :
    ∃ x, total (Walsh.rows (B G L s σ)) x = g := by
  classical
  refine span_constant ?_ g hg
  intro r hr
  let A := pinned G L s σ
  let R := fun x => if hx : x ∈ A then r ⟨x, hx⟩ else 0
  have hR : (fun x : ↥A => R x.val) = r := by funext x; simp [R, x.property]
  have hflip : ∀ e ∈ inversions G L s σ, R e.1 = R e.2 := by
    intro e he
    have h := Walsh.by_tree (B G L s σ) R (changed s e.1 e.2)
    rw [hR, hr] at h
    simp only [Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      sum_const_zero, mul_zero] at h
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((sum_eq_zero_iff_of_nonneg
      (fun e _ => sq_nonneg (R e.1 - R e.2))).mp h e (mem_filter.mpr ⟨he, rfl⟩)))
  refine ⟨R σ, fun x => ?_⟩
  rw [← congrFun hR x]
  exact constant_on_pinned_root hL R hflip x.property
    (mem_filter.mpr ⟨hσ, fun _ _ => rfl⟩)

private theorem pinned_bound (h : RemainingEnergy.{u})
    (hL : ∀ i, (L i).card ≤ 1 ∨ G.degree i + 2 ≤ (L i).card)
    (hpos : ∀ i ∈ s, 0 < spare G L s σ i) (hσ : σ ∈ Ω G L) (f : (V → ℕ) → ℝ) :
    finVar (pinned G L s σ) f ≤
      (∑ e ∈ inversions G L s σ, (f e.1 - f e.2) ^ 2 /
        (∑ i ∈ changed s e.1 e.2, spare G L s σ i)) /
      (2 * (pinned G L s σ).card) := by
  let A := pinned G L s σ
  let b := B G L s σ
  let Q := range 3 ∪ univ.biUnion L
  have hQ : 3 ≤ Q.card := by
    simpa using card_le_card (show range 3 ⊆ Q from subset_union_left)
  have hQL : ∀ i, L i ⊆ Q := fun i => (subset_biUnion_of_mem L (mem_univ i)).trans
    subset_union_right
  have curv := curvature_of_sectors G L s σ Q hQ hQL hpos (fun T hT e =>
    step_of_energy G L s σ T e (mem_powersetCard.mp hT).2 (full_leaf G L s σ T e)
      (h.deletionEnergy G L s σ T e (mem_powersetCard.mp hT).2))
  let w := fun d : Finset V => ∑ i ∈ d, if i ∈ s then spare G L s σ i else 0
  have hw (d : Finset V) : 0 ≤ w d :=
    sum_nonneg fun i _ => by split; exact (hpos i ‹_›).le; exact le_rfl
  have he (d : Finset V) (hd : d ⊆ s) :
      w d = ∑ i ∈ d, spare G L s σ i := sum_congr rfl fun _ hi => if_pos (hd hi)
  choose c hc hmin using fun k => exists_mem_eq_inf' (Walsh.trees_nonempty b k)
    (fun d => ∑ i ∈ d, spare G L s σ i)
  have hmark (k) : c k ⊆ s ∧ (c k).Nonempty := by
    obtain ⟨D, _, hD⟩ := mem_map.mp (hc k)
    rw [← hD]
    exact ⟨(Cube.act D).1, b.nonempty _ D⟩
  have ha (k) : 0 < Walsh.weight b k := by
    rw [Walsh.weight, hmin k]
    exact sum_pos (fun i hi => hpos i ((hmark k).1 hi)) (hmark k).2
  have hp : (0 : ℝ) < A.card := by exact_mod_cast card_pos.mpr (pinned_nonempty hσ s)
  let F := fun t : ↥A => f t.val
  have hm : ∑ t : ↥A, (F t - finE A f) = 0 := by
    rw [sum_coe_sort A (fun t => f t - finE A f), sum_sub_distrib, sum_const, nsmul_eq_mul,
      finE, mul_div_cancel₀ _ hp.ne', sub_self]
  have hg := gap_of_curvature ha curv (root_span G L s σ hL hσ) F _ hm
  have hcharge := charge_trees (inversions G L s σ) (fun e => changed s e.1 e.2)
    (Walsh.trees b) c hc (coeff (Walsh.rows b) F) w hw (fun e => f e.1 - f e.2)
    (Walsh.by_tree b f)
  have hc' (k) : w (c k) = Walsh.weight b k := (he _ (hmark k).1).trans (hmin k).symm
  have hd (x y : V → ℕ) : w (changed s x y) = ∑ i ∈ changed s x y, spare G L s σ i :=
    he _ (filter_subset _ _)
  simp_rw [hc', hd] at hcharge
  have hv : finVar A f = (∑ t : ↥A, (F t - finE A f) ^ 2) / A.card := by
    rw [sum_coe_sort A (fun t => (f t - finE A f) ^ 2)]
    simp only [finVar, finNormSq, finInner, finE, sq]
  rw [hv, ← div_div]
  apply div_le_div_of_nonneg_right _ hp.le
  exact (le_div_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr (by linarith only [hg, hcharge])

/-- Singleton lists contribute no tree flips. Pinning those coordinates
allows the original list spares to be used on every changed set. -/
theorem RemainingEnergy.rootTreeBound (h : RemainingEnergy.{u})
    (G : SimpleGraph V) [DecidableRel G.Adj] (L : V → Finset ℕ)
    (hL : ∀ i, (L i).card ≤ 1 ∨ G.degree i + 2 ≤ (L i).card) : RootTreeBound G L := by
  intro σ hσ f
  let s := univ.filter fun i => 1 < (L i).card
  have hp (i : V) (hi : i ∈ s) : 0 < ((L i).card : ℝ) - G.degree i := by
    have hd := (hL i).resolve_left (not_le.mpr (mem_filter.mp hi).2)
    exact sub_pos.mpr (by exact_mod_cast (by omega : G.degree i < (L i).card))
  have hs (i : V) (hi : i ∈ s) : 0 < spare G L s σ i :=
    (hp i hi).trans_le (list_spare_le G L s σ i)
  have hfix {x y : V → ℕ} (hx : x ∈ Ω G L) (hy : y ∈ Ω G L)
      (i : V) (hi : i ∉ s) : x i = y i := by
    have hcard : (L i).card ≤ 1 :=
      le_of_not_gt fun ht => hi (mem_filter.mpr ⟨mem_univ _, ht⟩)
    exact card_le_one.mp hcard _ (((mem_Ω_iff _ _ _).mp hx).1 i)
      _ (((mem_Ω_iff _ _ _).mp hy).1 i)
  have hstate : pinned G L s σ = Ω G L := by
    ext x
    exact mem_filter.trans ⟨And.left, fun hx => ⟨hx, hfix hx hσ⟩⟩
  have hc {x y : V → ℕ} (hx : x ∈ Ω G L) (hy : y ∈ Ω G L) :
      changed s x y = changed univ x y := by
    ext i
    simp only [changed, mem_filter, mem_univ, true_and]
    exact ⟨And.right, fun hn => ⟨Classical.byContradiction fun hi => hn (hfix hx hy i hi), hn⟩⟩
  have hu : pinned G L univ σ = Ω G L := by simp [pinned]
  have he : inversions G L s σ = inversions G L univ σ := by
    ext e
    rw [mem_inversions, mem_inversions, hstate, hu]
    exact and_congr_right fun hp => by rw [TreeFlip, TreeFlip, hc hp.1 hp.2]
  have hbound := pinned_bound G L s σ h hL hs hσ f
  rw [hstate, he] at hbound
  refine hbound.trans (div_le_div_of_nonneg_right (sum_le_sum ?_) (by positivity))
  intro e hmem
  have hm := (mem_inversions.mp hmem).1
  rw [hu] at hm
  rw [← hc hm.1 hm.2]
  by_cases hn : (changed s e.1 e.2).Nonempty
  · exact div_le_div_of_nonneg_left (sq_nonneg _)
      (sum_pos (fun i hi => hp i (mem_filter.mp hi).1) hn)
      (sum_le_sum fun i _ => list_spare_le G L s σ i)
  · simp [not_nonempty_iff_eq_empty.mp hn]

end Endpoint.Palette
