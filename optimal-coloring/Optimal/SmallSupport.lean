import Optimal.DomStationary

/-! # Finite support estimates for the small pinned space -/

open Finset ColoringFiveQuarters Endpoint.Pinning

namespace Optimal.Small

variable {α : Type*} {T : Finset α} {g : α → ℝ}

lemma value_le (hg : ∀ x ∈ T, 0 ≤ g x) {x : α} (hx : x ∈ T) :
    g x ≤ (T.card : ℝ) * finE T g := by
  have hn : (T.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (card_pos.mpr ⟨x, hx⟩).ne'
  rw [finE, mul_div_cancel₀ _ hn]
  exact single_le_sum hg hx

lemma center_le {K : ℝ} (hT : T.Nonempty) (h : ∀ x ∈ T, ∀ y ∈ T, (g x - g y)^2 ≤ K)
    {x : α} (hx : x ∈ T) : (g x - finE T g)^2 ≤ K := by
  calc
    _ = (finE T (fun y => g x - g y))^2 := by rw [finE_sub, finE_const T hT]
    _ ≤ _ := finE_sq_le _ hT _
    _ ≤ finE T (fun _ => K) := finE_mono _ fun y hy => by simpa [sq] using h x hx y hy
    _ = _ := finE_const _ hT _

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {q m : ℕ} {s : Finset V} {σ x y : V → ℕ} {i : V} {f : (V → ℕ) → ℝ}

/-- The colors at the live sites determine a pinned coloring. -/
lemma card_bound (hq : G.maxDegree + 2 ≤ q) (hs : s.card ≤ m) :
    ((pinned G (unifList q) s σ).card : ℝ) ≤ (q : ℝ)^m := by
  have hc : (pinned G (unifList q) s σ).card ≤
      (Fintype.piFinset (fun _ : ↥s => range q)).card := by
    refine card_le_card_of_injOn (fun x i => x i.val) ?_ ?_
    · intro x hx
      exact Fintype.mem_piFinset.mpr fun i => ((mem_Ω_iff ..).mp (mem_filter.mp hx).1).1 _
    · intro x hx y hy he
      funext i
      by_cases hi : i ∈ s
      · exact congrFun he ⟨i, hi⟩
      · exact ((mem_filter.mp hx).2 i hi).trans ((mem_filter.mp hy).2 i hi).symm
  have hcs : (pinned G (unifList q) s σ).card ≤ q^s.card := by
    simpa [Fintype.card_piFinset] using hc
  exact_mod_cast hcs.trans (Nat.pow_le_pow_right (by omega) hs)

/-- A heat-bath mean is bounded by the total mass. If the mean is zero,
the density at the current state must vanish as well. -/
lemma site_mean (hi : i ∈ s) (hf : ∀ x ∈ pinned G (unifList q) s σ, 0 ≤ f x)
    (hx : x ∈ pinned G (unifList q) s σ) :
    0 ≤ Pv G (unifList q) i f x ∧
    Pv G (unifList q) i f x ≤ (pinned G (unifList q) s σ).card *
      finE (pinned G (unifList q) s σ) f ∧
    (Pv G (unifList q) i f x = 0 → f x = 0) := by
  have hsub : pinned G (unifList q) {i} x ⊆ pinned G (unifList q) s σ := by
    intro y hy
    refine mem_filter.mpr ⟨(mem_filter.mp hy).1, fun j hj => ?_⟩
    have hji : j ∉ ({i} : Finset V) := fun h => hj ((mem_singleton.mp h).symm ▸ hi)
    exact ((mem_filter.mp hy).2 j hji).trans ((mem_filter.mp hx).2 j hj)
  have hx' : x ∈ pinned G (unifList q) {i} x :=
    mem_filter.mpr ⟨(mem_filter.mp hx).1, fun _ _ => rfl⟩
  rw [Pv_singleton hx']
  have hf' := fun y (hy : y ∈ pinned G (unifList q) {i} x) => hf y (hsub hy)
  refine ⟨finE_nonneg _ hf', ?_, ?_⟩
  · exact (finE_mono _ (g := fun _ => _) fun _ hy => value_le hf (hsub hy)).trans_eq
      (finE_const _ ⟨x, hx'⟩ _)
  · intro hz
    have h := value_le hf' hx'
    rw [hz, mul_zero] at h
    exact h.antisymm (hf x hx)

/-- Two states differing only at the updated site have the same mean. -/
lemma same_mean (hx : x ∈ pinned G (unifList q) s σ)
    (hy : y ∈ pinned G (unifList q) s σ) (h : ∀ j, j ≠ i → x j = y j)
    (f : (V → ℕ) → ℝ) : Pv G (unifList q) i f x = Pv G (unifList q) i f y := by
  have hx' : x ∈ pinned G (unifList q) {i} x :=
    mem_filter.mpr ⟨(mem_filter.mp hx).1, fun _ _ => rfl⟩
  have hy' : y ∈ pinned G (unifList q) {i} x :=
    mem_filter.mpr ⟨(mem_filter.mp hy).1, fun j hj => (h j (by simpa using hj)).symm⟩
  rw [Pv_singleton hx', Pv_singleton hy']

/-- A function of the local mean annihilates the centered residual. -/
lemma center_zero (G : SimpleGraph V) [DecidableRel G.Adj] (q : ℕ) (σ : V → ℕ)
    (hi : i ∈ s) (f : (V → ℕ) → ℝ) (w : ℝ → ℝ) :
    finE (pinned G (unifList q) s σ) (fun x =>
      w (Pv G (unifList q) i f x) * (f x - Pv G (unifList q) i f x)) = 0 := by
  let b := Pv G (unifList q) i f
  let d := fun x => w (b x) * (f x - b x)
  let T := pinned G (unifList q) s σ
  have h : ∀ x ∈ T, Pv G (unifList q) i d x = 0 := by
    intro x hx
    have hx' : x ∈ pinned G (unifList q) {i} x :=
      mem_filter.mpr ⟨(mem_filter.mp hx).1, fun _ _ => rfl⟩
    let A := pinned G (unifList q) {i} x
    have he : ∀ y ∈ A, d y = w (b x) * (f y - b x) := by
      intro y hy
      have hby : b y = b x := (Pv_singleton hy f).trans (Pv_singleton hx' f).symm
      simp only [d, hby]
    rw [Pv_singleton hx', finE_congr A he, finE_smul, finE_sub, finE_const A ⟨x, hx'⟩,
      ← Pv_singleton hx']
    exact mul_eq_zero_of_right _ (sub_self _)
  unfold T at h
  rw [← dom_finE_Pv hi, finE_congr _ h]
  simp [finE]

end Optimal.Small
