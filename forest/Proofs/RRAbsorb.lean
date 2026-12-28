import Proofs.RRSmall
import Proofs.RRScore
import Proofs.RRCrit
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Basic

/-! Absorption. Redrawing one block of low score replaces its cost by a small-block
estimate. Averaging over all blocks improves any valid bound, and random retention turns
the improvement into a constant that does not depend on the size of the system. -/
set_option autoImplicit false
noncomputable section
open scoped Classical
open Finset Function
namespace Forest.RR

variable {n q : ℕ} {W : Weight n q} {J : Fin n → Fin n → ℝ} {T K b L : ℝ}

/-- The hypothesis produced by entropic independence. -/
def Retains (W : Weight n q) (A : ℝ) : Prop :=
  ∀ (I : Finset (Fin n)) (p : ℝ), 0 < p → p ≤ 1 → ∀ f : Weight n q, (∀ x, 0 ≤ f x) →
    p^A * En W I f ≤ mean p I (fun U => En W U f)

theorem En_site_redraw (h : Local W J T K b L) {F : Finset (Fin n)} {i : Fin n} (hi : i ∈ F)
    {f : Weight n q} (hf : ∀ x, 0 ≤ f x) : En W {i} (av W F f) = 0 := by
  have hW := h.nn
  refine le_antisymm ?_ (En_nonneg hW _ (av_nn hW F hf))
  have h1 := En_mono hW (singleton_subset_iff.mpr hi) (av_nn hW F hf)
  have h2 := En_chain hW (subset_refl F) f
  linarith

/-- One round of absorption, for one retained set. -/
theorem absorb (h : Local W J T K b L) (hL : 0 ≤ L) {m N : ℕ} {a e C₀ : ℝ} (ha : 0 < a)
    (he : 0 < e) (hC₀ : 1 ≤ C₀) (hN : n + 1 ≤ N)
    (hsmall : ∀ F : Finset (Fin n), F.card ≤ m → ∀ f : Weight n q, (∀ x, 0 ≤ f x) →
      En W F f ≤ C₀ * ∑ i ∈ F, En W {i} f)
    (ha1 : 256 * C₀ * (1 + (m:ℝ)^2) ≤ a) (U : Finset (Fin n)) {x y : ℝ}
    (hx : 4*C₀ ≤ x) (hxy : x ≤ y)
    (hv : ∀ f : Weight n q, (∀ x, 0 ≤ f x) →
      En W U f ≤ ∑ i ∈ U, (x + y * low J a e m U i) * En W {i} f)
    {f : Weight n q} (hf : ∀ x, 0 ≤ f x) :
    En W U f ≤ ∑ i ∈ U, (x * (1 - 1/(4*N)) +
      y * (1 + (1 + 128*L)/N) * low J a e m U i) * En W {i} f := by
  have hW := h.nn
  obtain ⟨P, hPc, hP, hdis, hcov⟩ := blocks h.jnn h.jsymm ha he m U
  set z := low J a e m U with hz
  have z0 : ∀ i, 0 < z i := low_pos h.jnn ha.le he m U
  let ε : ℝ := (1 + (m:ℝ)^2)/a
  have hε0 : 0 ≤ ε := by positivity
  have hε : 256 * C₀ * ε ≤ 1 := by
    simp only [ε]
    rw [mul_div_assoc', div_le_one ha]; exact ha1
  have hε1 : ε ≤ 1/256 := by nlinarith
  let E : Fin n → ℝ := fun i => En W {i} f
  have hE : ∀ i, 0 ≤ E i := fun i => En_nonneg hW _ hf
  let w : Fin n → ℝ := fun i => x + y * z i
  have hy0 : 0 < y := by linarith
  have hw : ∀ i, 4*C₀ ≤ w i := fun i => by
    have := mul_pos hy0 (z0 i); simp only [w]; linarith
  have hw0 : ∀ i, 0 ≤ w i := fun i => by linarith [hw i]
  -- One block.
  have hone : ∀ F ∈ P, En W U f ≤ ∑ i ∈ U, (if i ∈ F then 1/2 else 1 + 64 * reach J F i) *
      (w i * E i) := by
    intro F hF
    obtain ⟨hFU, ⟨i₀, hi₀⟩, hFm, hzz, hb1, hb2⟩ := hP F hF
    have hsF := hsmall F hFm f hf
    have hEF := En_nonneg hW F hf
    have hreach : ∀ j ∈ U \ F, reach J F j ≤ 1/64 := fun j hj =>
      (single_le_sum (f := fun j => reach J F j) (fun j _ => reach_nn h.jnn F j) hj).trans
        (hb1.trans (by linarith : ε ≤ 1/64))
    have hsumw : ∑ j ∈ U \ F, reach J F j * w j ≤ ε * w i₀ := by
      have : ∀ j, reach J F j * w j = x * reach J F j + y * (reach J F j * z j) := fun j => by
        simp only [w]; ring
      simp only [this, sum_add_distrib, ← mul_sum]
      calc _ ≤ x * ε + y * (ε * z i₀) := add_le_add
            (mul_le_mul_of_nonneg_left hb1 (by linarith))
            (mul_le_mul_of_nonneg_left (hb2 i₀ hi₀) hy0.le)
        _ = _ := by simp only [w]; ring
    have hwF : ∀ i ∈ F, w i = w i₀ := fun i hi => by
      simp only [w]; rw [hzz i hi i₀ hi₀]
    have hred := hv (av W F f) (av_nn hW F hf)
    rw [← sum_sdiff hFU] at hred
    have hzero : ∑ i ∈ F, (x + y * z i) * En W {i} (av W F f) = 0 :=
      sum_eq_zero fun i hi => by rw [En_site_redraw h hi hf, mul_zero]
    rw [hzero, add_zero] at hred
    have hcr : ∑ j ∈ U \ F, (x + y * z j) * En W {j} (av W F f) ≤
        ∑ j ∈ U \ F, w j * (E j + 64 * reach J F j * (En W F f + E j)) := by
      refine sum_le_sum fun j hj => mul_le_mul_of_nonneg_left ?_ (hw0 j)
      exact cross h (mem_sdiff.mp hj).2 le_rfl (hreach j hj) hf
    have hsplit : ∑ j ∈ U \ F, w j * (E j + 64 * reach J F j * (En W F f + E j)) =
        64 * En W F f * ∑ j ∈ U \ F, reach J F j * w j +
          ∑ j ∈ U \ F, (1 + 64 * reach J F j) * (w j * E j) := by
      rw [mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun j _ => by ring
    have hblock : En W F f * (1 + 64 * (ε * w i₀)) ≤ ∑ i ∈ F, 1/2 * (w i * E i) := by
      have h1 : C₀ * (1 + 64 * (ε * w i₀)) ≤ 1/2 * w i₀ := by
        have h2 := hw i₀
        have h3 : 64 * C₀ * ε * w i₀ ≤ 1/4 * w i₀ :=
          mul_le_mul_of_nonneg_right (by linarith) (hw0 i₀)
        linarith
      have hS : 0 ≤ ∑ i ∈ F, E i := sum_nonneg fun i _ => hE i
      have h5 : 0 ≤ 1 + 64 * (ε * w i₀) := by
        have := mul_nonneg hε0 (hw0 i₀); linarith
      calc En W F f * (1 + 64 * (ε * w i₀))
          ≤ (C₀ * ∑ i ∈ F, E i) * (1 + 64 * (ε * w i₀)) := mul_le_mul_of_nonneg_right hsF h5
        _ = (C₀ * (1 + 64 * (ε * w i₀))) * ∑ i ∈ F, E i := by ring
        _ ≤ (1/2 * w i₀) * ∑ i ∈ F, E i := mul_le_mul_of_nonneg_right h1 hS
        _ = _ := by
            rw [mul_sum]
            exact sum_congr rfl fun i hi => by rw [hwF i hi]; ring
    have hfin : ∑ i ∈ U, (if i ∈ F then 1/2 else 1 + 64 * reach J F i) * (w i * E i) =
        ∑ j ∈ U \ F, (1 + 64 * reach J F j) * (w j * E j) + ∑ i ∈ F, 1/2 * (w i * E i) := by
      rw [← sum_sdiff hFU]
      congr 1
      · exact sum_congr rfl fun j hj => by rw [if_neg (mem_sdiff.mp hj).2]
      · exact sum_congr rfl fun j hj => by rw [if_pos hj]
    rw [hfin]
    have hch := En_chain hW hFU f
    have h7 : 64 * En W F f * ∑ j ∈ U \ F, reach J F j * w j ≤ 64 * En W F f * (ε * w i₀) :=
      mul_le_mul_of_nonneg_left hsumw (by positivity)
    linarith
  -- Average over the blocks and copies of the initial bound.
  have hN0 : (0:ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hPN : (P.card : ℝ) ≤ N := by exact_mod_cast (by omega : P.card ≤ N)
  have hsum : (N:ℝ) * En W U f ≤ ∑ i ∈ U, (((N:ℝ) - P.card) +
      ∑ F ∈ P, (if i ∈ F then 1/2 else 1 + 64 * reach J F i)) * (w i * E i) := by
    have h1 : ((N:ℝ) - P.card) * En W U f ≤ ∑ i ∈ U, ((N:ℝ) - P.card) * (w i * E i) := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (hv f hf) (by linarith)
    have h2 := sum_le_sum hone
    rw [sum_const, nsmul_eq_mul, sum_comm] at h2
    simp only [add_mul, sum_mul, sum_add_distrib]
    linarith
  -- The coefficient at each site.
  have hcoef : ∀ i ∈ U, (((N:ℝ) - P.card) +
      ∑ F ∈ P, (if i ∈ F then 1/2 else 1 + 64 * reach J F i)) * w i ≤
        N * (x * (1 - 1/(4*N)) + y * (1 + (1 + 128*L)/N) * z i) := by
    intro i hi
    have hexp : (N:ℝ) * (x * (1 - 1/(4*N)) + y * (1 + (1 + 128*L)/N) * z i) =
        N * w i - x/4 + (1 + 128*L) * (y * z i) := by
      simp only [w]; field_simp; ring
    rw [hexp]
    have hyz : 0 < y * z i := mul_pos hy0 (z0 i)
    -- total weight arriving from a family of disjoint blocks
    have harr : ∀ Q ⊆ P, ∀ S : Finset (Fin n), (∀ F ∈ Q, F ⊆ S) →
        ∑ F ∈ Q, reach J F i ≤ ∑ j ∈ S, J i j := by
      intro Q hQ S hS
      have hd : (Q : Set (Finset (Fin n))).PairwiseDisjoint id := fun F hF F' hF' hne =>
        hdis F (hQ hF) F' (hQ hF') hne
      calc ∑ F ∈ Q, reach J F i = ∑ j ∈ Q.biUnion id, J j i := (sum_biUnion hd).symm
        _ ≤ ∑ j ∈ S, J j i := sum_le_sum_of_subset_of_nonneg
            (biUnion_subset.mpr fun F hF => hS F hF) fun j _ _ => h.jnn j i
        _ = _ := sum_congr rfl fun j _ => h.jsymm j i
    by_cases hc : ∃ F ∈ P, i ∈ F
    · obtain ⟨F, hF, hiF⟩ := hc
      have hs1 : ∑ F' ∈ P, (if i ∈ F' then (1/2:ℝ) else 1 + 64 * reach J F' i) ≤
          P.card - 1/2 + 64 * ε := by
        rw [← add_sum_erase P _ hF, if_pos hiF]
        have h3 : ∀ F' ∈ P.erase F, (if i ∈ F' then (1/2:ℝ) else 1 + 64 * reach J F' i) =
            1 + 64 * reach J F' i := by
          intro F' hF'
          obtain ⟨hne, hF'P⟩ := mem_erase.mp hF'
          exact if_neg (disjoint_left.mp (hdis F hF F' hF'P hne.symm) hiF)
        rw [sum_congr rfl h3, sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul, mul_one,
          card_erase_of_mem hF, Nat.cast_sub (card_pos.mpr ⟨F, hF⟩)]
        have h4 : ∑ F' ∈ P.erase F, reach J F' i ≤ ε := by
          refine (harr _ (erase_subset _ _) (U \ F) fun F' hF' => ?_).trans ?_
          · obtain ⟨hne, hF'P⟩ := mem_erase.mp hF'
            intro j hj
            exact mem_sdiff.mpr ⟨(hP F' hF'P).1 hj,
              fun hjF => disjoint_left.mp (hdis F hF F' hF'P hne.symm) hjF hj⟩
          · refine le_trans (sum_le_sum fun j _ => ?_) (hP F hF).2.2.2.2.1
            exact single_le_sum (f := fun k => J k j) (fun k _ => h.jnn k j) hiF
        push_cast
        linarith
      have h5 : (((N:ℝ) - P.card) + ∑ F ∈ P, (if i ∈ F then (1/2:ℝ) else 1 + 64 * reach J F i))
          ≤ N - 1/4 := by linarith
      have h6 := mul_le_mul_of_nonneg_right h5 (hw0 i)
      have h7 : x ≤ w i := by simp only [w]; linarith
      have h8 : 0 ≤ (1 + 128*L) * (y * z i) := by positivity
      linarith
    · push Not at hc
      have hz1 : 1 ≤ z i := by
        by_contra hlt
        obtain ⟨F, hF, hiF⟩ := hcov i hi (not_le.mp hlt)
        exact hc F hF hiF
      have hs1 : ∑ F' ∈ P, (if i ∈ F' then (1/2:ℝ) else 1 + 64 * reach J F' i) ≤
          P.card + 64 * L := by
        rw [sum_congr rfl fun F' hF' => if_neg (hc F' hF'), sum_add_distrib, ← mul_sum,
          sum_const, nsmul_eq_mul, mul_one]
        have := harr P subset_rfl univ fun F _ => subset_univ F
        have := h.jrow i
        linarith
      have h5 : (((N:ℝ) - P.card) + ∑ F ∈ P, (if i ∈ F then (1/2:ℝ) else 1 + 64 * reach J F i))
          ≤ N + 64 * L := by linarith
      have h6 := mul_le_mul_of_nonneg_right h5 (hw0 i)
      have h7 : x ≤ y * z i := by nlinarith
      have h8 : w i ≤ 2 * (y * z i) := by simp only [w]; linarith
      have h9 : 64 * L * w i ≤ 64 * L * (2 * (y * z i)) :=
        mul_le_mul_of_nonneg_left h8 (by positivity)
      nlinarith
  have hfinal : (N:ℝ) * En W U f ≤ N * ∑ i ∈ U, (x * (1 - 1/(4*N)) +
      y * (1 + (1 + 128*L)/N) * z i) * E i := by
    refine hsum.trans ?_
    rw [mul_sum]
    refine sum_le_sum fun i hi => ?_
    have := mul_le_mul_of_nonneg_right (hcoef i hi) (hE i)
    linarith
  exact le_of_mul_le_mul_left hfinal hN0

/-- Iterating the absorption at one retained set. -/
theorem absorb_iter (h : Local W J T K b L) (hL : 0 ≤ L) {m : ℕ} {a e C₀ M : ℝ} (ha : 0 < a)
    (he : 0 < e) (hC₀ : 1 ≤ C₀)
    (hsmall : ∀ F : Finset (Fin n), F.card ≤ m → ∀ f : Weight n q, (∀ x, 0 ≤ f x) →
      En W F f ≤ C₀ * ∑ i ∈ F, En W {i} f)
    (ha1 : 256 * C₀ * (1 + (m:ℝ)^2) ≤ a) (hM : 4*C₀ ≤ M) (U : Finset (Fin n))
    (hv : ∀ f : Weight n q, (∀ x, 0 ≤ f x) → En W U f ≤ M * ∑ i ∈ U, En W {i} f) (t : ℕ)
    {f : Weight n q} (hf : ∀ x, 0 ≤ f x) :
    En W U f ≤ ∑ i ∈ U, ((4*C₀ + M * Real.exp (-(t:ℝ))) +
      2*M*Real.exp (4*(1+128*L)*t) * low J a e m U i) * En W {i} f := by
  set N := n + 1 with hN
  have hN0 : (0:ℝ) < N := by exact_mod_cast Nat.succ_pos n
  have hN1 : (1:ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  set R := 1 + 128*L with hR
  have hR0 : 0 < R := by positivity
  let r : ℝ := 1 - 1/(4*N)
  have hr0 : 0 ≤ r := by
    have : 1/(4*(N:ℝ)) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    simp only [r]; linarith
  have hr1 : r ≤ 1 := by
    have : 0 ≤ 1/(4*(N:ℝ)) := by positivity
    simp only [r]; linarith
  let s : ℝ := 1 + R/N
  have hs1 : 1 ≤ s := by
    have : 0 ≤ R/N := by positivity
    simp only [s]; linarith
  have hM0 : 0 < M := by linarith
  have z0 : ∀ i, 0 < low J a e m U i := low_pos h.jnn ha.le he m U
  have step : ∀ k : ℕ, ∀ f : Weight n q, (∀ x, 0 ≤ f x) →
      En W U f ≤ ∑ i ∈ U, ((4*C₀ + M * r^k) + (2*M*s^k) * low J a e m U i) * En W {i} f := by
    intro k
    induction k with
    | zero =>
      intro f hf
      refine (hv f hf).trans ?_
      rw [mul_sum]
      refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_right ?_ (En_nonneg h.nn _ hf)
      have := mul_pos hM0 (z0 i)
      simp only [pow_zero, mul_one]
      linarith
    | succ k ih =>
      intro f hf
      have hrk : r^k ≤ 1 := pow_le_one₀ hr0 hr1
      have hrk0 : 0 ≤ r^k := pow_nonneg hr0 k
      have hsk : 1 ≤ s^k := one_le_pow₀ hs1
      refine (absorb h hL ha he hC₀ (le_refl N) hsmall ha1 U
        (x := 4*C₀ + M*r^k) (y := 2*M*s^k)
        (le_add_of_nonneg_right (mul_nonneg hM0.le hrk0)) ?_ ih hf).trans ?_
      · nlinarith [mul_le_mul_of_nonneg_left hrk hM0.le, mul_le_mul_of_nonneg_left hsk hM0.le]
      · refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_right ?_ (En_nonneg h.nn _ hf)
        refine add_le_add ?_ (le_of_eq ?_)
        · change (4*C₀ + M*r^k) * r ≤ _
          have : 4*C₀*r ≤ 4*C₀ := mul_le_of_le_one_right (by linarith) hr1
          calc (4*C₀ + M*r^k) * r = 4*C₀*r + M*r^(k+1) := by ring
            _ ≤ _ := by linarith
        · change 2*M*s^k * s * _ = _
          ring
  refine (step (4*N*t) f hf).trans ?_
  refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_right ?_ (En_nonneg h.nn _ hf)
  have e1 : r^(4*N*t) ≤ Real.exp (-(t:ℝ)) := by
    have h1 : r ≤ Real.exp (-(1/(4*N))) := by
      have := Real.add_one_le_exp (-(1/(4*(N:ℝ))))
      simp only [r]; linarith
    calc r^(4*N*t) ≤ (Real.exp (-(1/(4*N))))^(4*N*t) := pow_le_pow_left₀ hr0 h1 _
      _ = _ := by rw [← Real.exp_nat_mul]; congr 1; push_cast; field_simp
  have e2 : s^(4*N*t) ≤ Real.exp (4*R*t) := by
    have h1 : s ≤ Real.exp (R/N) := by
      have := Real.add_one_le_exp (R/N)
      simp only [s]; linarith
    calc s^(4*N*t) ≤ (Real.exp (R/N))^(4*N*t) := pow_le_pow_left₀ (by linarith) h1 _
      _ = _ := by rw [← Real.exp_nat_mul]; congr 1; push_cast; field_simp
  have := (z0 i).le
  gcongr

/-- A valid common bound improves. -/
theorem improve (h : Local W J T K b L) (hL : 0 ≤ L) {A : ℝ} (hret : Retains W A)
    {m : ℕ} {a C₀ M p : ℝ} (ha : 0 < a) (hp : 0 < p) (hp1 : p ≤ 1) (hC₀ : 1 ≤ C₀)
    (hsmall : ∀ F : Finset (Fin n), F.card ≤ m → ∀ f : Weight n q, (∀ x, 0 ≤ f x) →
      En W F f ≤ C₀ * ∑ i ∈ F, En W {i} f)
    (ha1 : 256 * C₀ * (1 + (m:ℝ)^2) ≤ a) (hM : 4*C₀ ≤ M) (t : ℕ)
    (hpar : Real.exp (-(t:ℝ)) + 2 * Real.exp (4*(1+128*L)*t) * (growth a L m m * p^m) ≤ p^A/2)
    (hv : TensorAll W M) : TensorAll W (4*C₀/p^A + M/2) := by
  intro I f hf
  have hpA : 0 < p^A := Real.rpow_pos_of_pos hp A
  have hM0 : 0 < M := by linarith
  have hE : ∀ i, 0 ≤ En W {i} f := fun i => En_nonneg h.nn _ hf
  have h1 := hret I p hp hp1 f hf
  let X := 4*C₀ + M * Real.exp (-(t:ℝ))
  let Y := 2*M*Real.exp (4*(1+128*L)*t)
  have hX : 0 ≤ X := by have := Real.exp_pos (-(t:ℝ)); positivity
  have hY : 0 ≤ Y := by positivity
  have h2 : mean p I (fun U => En W U f) ≤ mean p I (fun U => ∑ i ∈ I,
      (X * En W {i} f + (Y * En W {i} f) * (if i ∈ U then low J a (p^m) m U i else 0))) := by
    refine mean_mono hp.le hp1 fun U hU => ?_
    refine (absorb_iter h hL ha (pow_pos hp m) hC₀ hsmall ha1 hM U (hv U) t hf).trans ?_
    have h3 : ∀ i ∈ U, (X + Y * low J a (p^m) m U i) * En W {i} f = X * En W {i} f +
        (Y * En W {i} f) * (if i ∈ U then low J a (p^m) m U i else 0) := fun i hi => by
      rw [if_pos hi]; ring
    rw [sum_congr rfl h3]
    refine sum_le_sum_of_subset_of_nonneg hU fun i _ hi => ?_
    rw [if_neg hi, mul_zero, add_zero]
    exact mul_nonneg hX (hE i)
  rw [mean_sum] at h2
  simp only [mean_add, mean_const, mean_smul] at h2
  have h4 : ∀ i ∈ I, X * En W {i} f + (Y * En W {i} f) *
      mean p I (fun U => if i ∈ U then low J a (p^m) m U i else 0) ≤
        (X + Y * (growth a L m m * p^m)) * En W {i} f := by
    intro i hi
    have := mul_le_mul_of_nonneg_left (mean_low h.jnn ha.le h.jrow hL hp hp1 m hi)
      (mul_nonneg hY (hE i))
    linarith
  have h5 := h1.trans (h2.trans (sum_le_sum h4))
  rw [← mul_sum] at h5
  have hS : 0 ≤ ∑ i ∈ I, En W {i} f := sum_nonneg fun i _ => hE i
  have h6 : X + Y * (growth a L m m * p^m) ≤ 4*C₀ + M * (p^A/2) := by
    have := mul_le_mul_of_nonneg_left hpar hM0.le
    simp only [X, Y]; linarith
  have h7 : p^A * En W I f ≤ p^A * ((4*C₀/p^A + M/2) * ∑ i ∈ I, En W {i} f) := by
    refine (h5.trans (mul_le_mul_of_nonneg_right h6 hS)).trans (le_of_eq ?_)
    field_simp
  exact le_of_mul_le_mul_left h7 hpA

/-- Parameters chosen before the system. -/
theorem parameters (A L : ℝ) (hA : 0 ≤ A) (hL : 0 ≤ L) (B : ℝ) (hB : 1 ≤ B) :
    ∃ (m : ℕ) (a p : ℝ) (t : ℕ), 0 < a ∧ 0 < p ∧ p ≤ 1 ∧
      256 * B^m * (1 + (m:ℝ)^2) ≤ a ∧
      Real.exp (-(t:ℝ)) + 2 * Real.exp (4*(1+128*L)*t) * (growth a L m m * p^m) ≤ p^A/2 := by
  set R := 1 + 128*L with hR
  have hR0 : 0 < R := by positivity
  set H := 4*(A+1) with hH
  have hH0 : 0 < H := by positivity
  obtain ⟨m, hm⟩ := exists_nat_ge (A + H*(4*R+1))
  let a := 256 * B^m * (1 + (m:ℝ)^2)
  have ha : 0 < a := by positivity
  let G := growth a L m m
  have hG : 0 ≤ G := growth_nn ha.le hL m m
  obtain ⟨t, ht⟩ := exists_nat_ge (4 * (2 + 4*G))
  refine ⟨m, a, Real.exp (-(t/H)), t, ha, Real.exp_pos _, ?_, le_rfl, ?_⟩
  · exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
  · have ht0 : (0:ℝ) ≤ t := Nat.cast_nonneg t
    have e1 : (Real.exp (-(t/H)))^A = Real.exp (-(A*(t/H))) := by
      rw [← Real.exp_mul]; congr 1; ring
    have e2 : (Real.exp (-(t/H)))^m = Real.exp (-(m*(t/H))) := by
      rw [← Real.exp_nat_mul]; congr 1; ring
    rw [e1, e2]
    have hAH : A/H ≤ 1/4 := by rw [div_le_div_iff₀ hH0 (by norm_num)]; linarith
    have b0 : A*(t/H) ≤ t/4 := by
      calc A*(t/H) = A/H*t := by ring
        _ ≤ 1/4*t := mul_le_mul_of_nonneg_right hAH ht0
        _ = _ := by ring
    have b1 : Real.exp (-(t:ℝ)) ≤ Real.exp (-(A*(t/H))) * Real.exp (-(t/4)) := by
      rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
    have b2 : Real.exp (4*R*t) * Real.exp (-(m*(t/H))) ≤
        Real.exp (-(A*(t/H))) * Real.exp (-(t/4)) := by
      rw [← Real.exp_add, ← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have h1 : (A + H*(4*R+1)) * (t/H) ≤ m * (t/H) :=
        mul_le_mul_of_nonneg_right hm (by positivity)
      have h2 : (A + H*(4*R+1)) * (t/H) = A*(t/H) + (4*R+1)*t := by field_simp
      linarith
    have b3 : (1 + 2*G) * Real.exp (-(t/4)) ≤ 1/2 := by
      have h1 := Real.add_one_le_exp (t/4)
      have h2 : Real.exp (-((t:ℝ)/4)) * Real.exp (t/4) = 1 := by
        rw [← Real.exp_add]; simp
      have h3 : 2 + 4*G ≤ Real.exp (t/4) := by linarith
      have h4 := mul_le_mul_of_nonneg_left h3 (Real.exp_pos (-((t:ℝ)/4))).le
      linarith
    have hP := Real.exp_pos (-(A*(t/H)))
    calc Real.exp (-(t:ℝ)) + 2 * Real.exp (4*R*t) * (G * Real.exp (-(m*(t/H))))
        = Real.exp (-(t:ℝ)) + 2*G * (Real.exp (4*R*t) * Real.exp (-(m*(t/H)))) := by ring
      _ ≤ Real.exp (-(A*(t/H))) * Real.exp (-(t/4)) +
            2*G * (Real.exp (-(A*(t/H))) * Real.exp (-(t/4))) :=
          add_le_add b1 (mul_le_mul_of_nonneg_left b2 (by positivity))
      _ = Real.exp (-(A*(t/H))) * ((1 + 2*G) * Real.exp (-(t/4))) := by ring
      _ ≤ Real.exp (-(A*(t/H))) * (1/2) := mul_le_mul_of_nonneg_left b3 hP.le
      _ = _ := by ring

/-- Uniform tensorization from the local hypotheses and entropy retention. -/
theorem tensor_uniform (T K b L : ℝ) (hb : 0 < b) (hb1 : b ≤ 1) (hL : 0 ≤ L) {A : ℝ}
    (hA : 0 ≤ A) : ∃ C : ℝ, 1 ≤ C ∧
    ∀ (n q : ℕ) (W : Weight n q) (J : Fin n → Fin n → ℝ), Local W J T K b L →
      Retains W A → TensorAll W C := by
  let B := 3 + 8*K^2/b
  have hB : 1 ≤ B := by
    have : 0 ≤ 8*K^2/b := by positivity
    simp only [B]; linarith
  obtain ⟨m, a, p, t, ha, hp, hp1, ha1, hpar⟩ := parameters A L hA hL B hB
  let C₀ := B^m
  have hC₀ : 1 ≤ C₀ := one_le_pow₀ hB
  have hpA : 0 < p^A := Real.rpow_pos_of_pos hp A
  have hpA1 : p^A ≤ 1 := Real.rpow_le_one hp.le hp1 hA
  let D := 4*C₀/p^A
  have hD : 4*C₀ ≤ D := by
    simp only [D]; rw [le_div_iff₀ hpA]
    exact mul_le_of_le_one_right (by linarith) hpA1
  refine ⟨2*D, by linarith, ?_⟩
  intro n q W J h hret
  have hsm : ∀ F : Finset (Fin n), F.card ≤ m → ∀ f : Weight n q, (∀ x, 0 ≤ f x) →
      En W F f ≤ C₀ * ∑ i ∈ F, En W {i} f := fun F hF f hf =>
    (small_block h hb hb1 F hf).trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ hB hF) (sum_nonneg fun i _ => En_nonneg h.nn _ hf))
  let M₀ := 2*D + B^n
  have hBn : 1 ≤ B^n := one_le_pow₀ hB
  have hseq : ∀ k : ℕ, ∃ M, 4*C₀ ≤ M ∧ M ≤ 2*D + (1/2:ℝ)^k * M₀ ∧ TensorAll W M := by
    intro k
    induction k with
    | zero =>
      refine ⟨M₀, by simp only [M₀]; linarith, by simp only [pow_zero, one_mul]; linarith, ?_⟩
      intro U f hf
      refine (small_block h hb hb1 U hf).trans (mul_le_mul_of_nonneg_right ?_
        (sum_nonneg fun i _ => En_nonneg h.nn _ hf))
      have h1 : B^U.card ≤ B^n :=
        pow_le_pow_right₀ hB ((card_le_univ U).trans_eq (Fintype.card_fin n))
      have h2 : 3 + 8*K^2/b = B := rfl
      rw [h2]; simp only [M₀]; linarith
    | succ k ih =>
      obtain ⟨M, h1, h2, h3⟩ := ih
      refine ⟨D + M/2, by linarith, ?_, improve h hL hret ha hp hp1 hC₀ hsm ha1 h1 t hpar h3⟩
      rw [pow_succ]
      linarith
  -- Pass to the limit.
  intro U f hf
  have hS : 0 ≤ ∑ i ∈ U, En W {i} f := sum_nonneg fun i _ => En_nonneg h.nn _ hf
  have hlim : Filter.Tendsto (fun k : ℕ => (2*D + (1/2:ℝ)^k * M₀) * ∑ i ∈ U, En W {i} f)
      Filter.atTop (nhds ((2*D + 0 * M₀) * ∑ i ∈ U, En W {i} f)) :=
    ((tendsto_const_nhds.add ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
      (by norm_num)).mul_const M₀)).mul_const _)
  rw [zero_mul, add_zero] at hlim
  refine ge_of_tendsto' hlim fun k => ?_
  obtain ⟨M, -, hM, hT⟩ := hseq k
  exact (hT U f hf).trans (mul_le_mul_of_nonneg_right hM hS)

end Forest.RR
