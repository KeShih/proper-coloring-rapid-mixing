import Thermal.Anchor
open Finset
open Optimal (smallDiff)
noncomputable section
namespace Thermal

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {q Q m : ℕ} {s : Finset V} {x σ : V → ℕ} {i : V} {B b : ℝ}
  {f : (V → ℕ) → ℝ}

def meanCost (b : ℝ) (Q m : ℕ) :=
  (2 + 2 * (Q : ℝ)^m) * pathCost b Q m

def atomCost (b : ℝ) (Q m : ℕ) :=
  (20 + 4 * ((Q : ℝ)^m / b^(Q*m))) * meanCost b Q m +
    (((Q*m : ℕ) : ℝ) + 1) * (1 + 4 * ((Q : ℝ)^m * meanCost b Q m))

def smallCost (b : ℝ) (Q m : ℕ) := (Q : ℝ)^m * atomCost b Q m

lemma atomCost_nn (hb : 0 < b) (Q m : ℕ) : 0 ≤ atomCost b Q m := by
  unfold atomCost meanCost pathCost
  positivity

lemma smallCost_nn (hb : 0 < b) (Q m : ℕ) : 0 ≤ smallCost b Q m :=
  mul_nonneg (by positivity) (atomCost_nn hb _ _)

private lemma atom_bound (hB : 0 < B) (h1 : B ≤ 1) (hb : 0 < b) (hb1 : b ≤ 1)
    (hΔ : G.maxDegree ≤ Q) (hc : G.maxDegree + 2 ≤ q ∨ b ≤ B)
    (hs : s.card ≤ m) (hf : ∀ x ∈ pin q s σ, 0 ≤ f x)
    (hmean : 0 < E (law G hB) (pin q s σ) f) (hx : x ∈ pin q s σ)
    (hcard : ((pin q s σ).card : ℝ) ≤ (Q : ℝ)^m)
    (hhell : ∀ x ∈ pin q s σ, (law G hB).w x * hell (f x) (E (law G hB) (pin q s σ) f)
      ≤ meanCost b Q m * energy (law G hB) q s σ f) :
    (law G hB).w x * smallDiff (f x) (E (law G hB) (pin q s σ) f) ≤
      atomCost b Q m * energy (law G hB) q s σ f := by
  let ν := law G hB
  let T := pin q s σ
  let M := E ν T f
  let D := energy ν q s σ f
  let N := (Q : ℝ)^m
  let H := meanCost b Q m
  let d := Q*m
  have hD : 0 ≤ D := energy_nn ν hf
  have hH : 0 ≤ H := by unfold H meanCost pathCost; positivity
  have hd : 0 < b^d := pow_pos hb _
  have hn : 1 ≤ N := le_trans (by exact_mod_cast
    (show 1 ≤ (pin q s σ).card from card_pos.mpr ⟨x,hx⟩)) hcard
  have hnb : N ≤ N / b^d := le_div_self (zero_le_one.trans hn) hd (pow_le_one₀ hb.le hb1)
  have hxw := (ν.pos x).le
  have hft := hf x hx
  have hl : ν.w x * hell (f x) M ≤ H*D := hhell _ hx
  have hd' : 0 ≤ (d : ℝ) := Nat.cast_nonneg _
  let A := 20 + 4 * (N / b^d)
  have hA : 0 ≤ A := by unfold A; positivity
  have low (hle : smallDiff (f x) M ≤ A * hell (f x) M) :
      ν.w x * smallDiff (f x) M ≤ atomCost b Q m * D := by
    calc
      _ ≤ ν.w x * (A * hell (f x) M) := mul_le_mul_of_nonneg_left hle hxw
      _ ≤ A * (H * D) := by rw [mul_left_comm]; exact mul_le_mul_of_nonneg_left hl hA
      _ ≤ _ := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right
          (show 0 ≤ ((d : ℝ)+1)*(1+4*(N*H)) by positivity)) hD
  by_cases hgood : ∀ y ∈ T, b^d * ν.w y ≤ ν.w x
  · have hcap := cap_ratio hd.le hx hf hcard hgood
    refine low (diff_bounded hmean hft (hn.trans hnb) ?_)
    rw [div_mul_eq_mul_div, le_div_iff₀ hd]
    exact hcap
  have hq : G.maxDegree + 2 ≤ q := hc.resolve_right (by
    intro h
    exact hgood (fun y hy =>
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hb.le h _) (ν.pos y).le).trans
        (weight_ratio hB h1 hΔ hs hy hx)))
  have hbad : ¬ Clean G s x := fun h => hgood (fun y hy =>
    (mul_le_of_le_one_left (ν.pos y).le (pow_le_one₀ hb.le hb1)).trans (clean_max hB h1 hx h hy))
  obtain ⟨i,hi,y,hy,hyx,hw⟩ := heavier hB h1 hq hx hbad
  let a := P ν q i f x
  by_cases ha : 0 < a
  case neg =>
    have hfib := fiber_nonneg hi hf hx
    have hx' := own (mem_filter.mp hx).1 {i}
    have hz : f x = 0 := hft.eq_or_lt.elim Eq.symm fun h' =>
      False.elim (ha (mean_pos ν _ ⟨x,hx'⟩ hfib ⟨x,hx',h'⟩))
    refine low (diff_bounded hmean hft (hn.trans hnb) ?_)
    rw [hz]
    exact mul_nonneg (zero_le_one.trans (hn.trans hnb)) hmean.le
  have hcap := cap_ratio (pow_nonneg hB.le d) hx hf hcard
    (fun z hz => weight_ratio hB h1 hΔ hs hz hx)
  have hrare := diff_rare hmean hft ha (hn.trans hnb) hB
    (hcap.trans (mul_le_mul_of_nonneg_right hnb hmean.le))
  have haH : ν.w x * (hell a M / B) ≤ N * (H*D) :=
    heavy_mean ν hi hx hf hB ⟨y,hyx,hw⟩ (sum_cap hcard (mul_nonneg hH hD) hhell)
  have had : ν.w x * smallDiff (f x) a ≤ D := edge_diff ν hi hf hx
  change ν.w x * smallDiff (f x) M ≤ (A*H + ((d:ℝ)+1)*(1+4*(N*H)))*D
  refine (mul_le_mul_of_nonneg_left hrare hxw).trans ?_
  change ν.w x * (A * hell (f x) M + ((d:ℝ)+1) * (smallDiff (f x) a + 4*(hell a M/B))) ≤ _
  linarith only [mul_le_mul_of_nonneg_left hl hA,
    mul_le_mul_of_nonneg_left had (by positivity : 0 ≤ (d:ℝ)+1),
    mul_le_mul_of_nonneg_left haH (by positivity : 0 ≤ (d:ℝ)+1)]

theorem small_AT (hB : 0 < B) (h1 : B ≤ 1) (hb : 0 < b) (hb1 : b ≤ 1)
    (hq : 0 < q) (hqQ : q ≤ Q) (hΔ : G.maxDegree ≤ Q)
    (hc : G.maxDegree + 2 ≤ q ∨ b ≤ B) (hσ : σ ∈ space V q) (hs : s.card ≤ m) :
    PinnedAT (law G hB) q s σ (fun _ => smallCost b Q m) := by
  intro f hf
  let ν := law G hB
  let T := pin q s σ
  let D := energy ν q s σ f
  have hD : 0 ≤ D := energy_nn ν hf
  have ht := pin_ne hσ s
  have hcard := pin_card hq hqQ hs σ
  rw [← mul_sum]
  apply le_of_mul_le_mul_left _ (Z_pos ν T ht)
  rw [mul_left_comm (Z ν T)]
  change Z ν T * ent ν T f ≤ smallCost b Q m * D
  by_cases hp : ∃ x ∈ T, 0 < f x
  · obtain ⟨z,hz,h⟩ := anchors hB h1 hb hb1 hΔ hc hσ hs hf
    have hh := anchor_bound hf hcard (mul_nonneg (pathCost_pos hb _ _).le hD) z hz h
    simp only [← mul_assoc] at hh
    rw [← E_diff ν ht, smallCost, mul_assoc]
    refine sum_cap hcard (mul_nonneg (atomCost_nn hb _ _) hD) fun x hx => ?_
    exact atom_bound hB h1 hb hb1 hΔ hc hs hf (mean_pos ν T ht hf hp) hx hcard hh
  · push Not at hp
    have hz (x) (hx : x ∈ T) := le_antisymm (hp x hx) (hf x hx)
    have hzero : ent ν T f = 0 := by
      unfold ent
      rw [E_congr ν T (g := fun _ => Optimal.phi 0) (fun x hx => by rw [hz x hx]),
        E_congr ν T (g := fun _ => 0) hz,E_const ν T ht,E_const ν T ht,sub_self]
    rw [hzero,mul_zero]
    exact mul_nonneg (smallCost_nn hb _ _) hD

end Thermal
