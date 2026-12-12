import Endpoint.ForestApplications

/-! # Physical energy after observing a random sequence of true colors -/

open Finset ColoringFiveQuarters Endpoint.Pinning

namespace Endpoint.Slack

universe u

variable {W : Type u} [Fintype W] [DecidableEq W]
    {G : SimpleGraph W} [DecidableRel G.Adj] {q : ℕ}

omit [Fintype W] [DecidableEq W] in
private lemma avg_sum {α : Type*} (T : Finset α) (s : Finset W) (f : W → α → ℝ) :
    finE T (fun x => ∑ j ∈ s, f j x) = ∑ j ∈ s, finE T (f j) := by
  unfold finE
  rw [sum_comm, sum_div]

/-- A single true pin preserves all the physical energies at surviving
sites after averaging over the observed color. -/
lemma pin_norm {s : Finset W} {σ : W → ℕ} (i : W) (f : (W → ℕ) → ℝ) :
    finE (pinned G (unifList q) s σ) (fun x =>
      finNormSq (pinned G (unifList q) (s.erase i) x) f) =
    finNormSq (pinned G (unifList q) s σ) f := by
  refine Eq.trans (finE_congr _ ?_)
    (finE_given (pinned G (unifList q) s σ) (fun x => x i) (fun x => f x * f x))
  intro x hx
  rw [pinned_erase hx]
  rfl

/-- A uniform Poincaré bound on each possible terminal fiber also
bounds the expected retained variance, with the same coefficient.
Only the coordinates of H are selected for observation. -/
theorem run_le {B : ℝ} (hB : 0 ≤ B) {k : ℕ}
    (hbase : ∀ s : Finset W, s.card ≤ k → ∀ σ ∈ Ω G (unifList q),
      ∀ f : (W → ℕ) → ℝ, finVar (pinned G (unifList q) s σ) f ≤
        ∑ i ∈ s, B * finNormSq (pinned G (unifList q) s σ) (Qv G (unifList q) i f))
    (f : (W → ℕ) → ℝ) (t : ℕ) {J : W → Finset ℕ} {s H : Finset W} {σ : W → ℕ}
    (hσ : σ ∈ Ω G (unifList q)) (hJ : Ω G J = pinned G (unifList q) s σ)
    (hH : H ⊆ s) (ht : t ≤ H.card) (hk : s.card ≤ t + k) :
    TruePin.run G f t J H ≤
      ∑ i ∈ s, B * finNormSq (pinned G (unifList q) s σ) (Qv G (unifList q) i f) := by
  induction t generalizing J s H σ with
  | zero =>
    rw [TruePin.run,hJ]
    exact hbase s (by omega) σ hσ f
  | succ t ih =>
    let T := pinned G (unifList q) s σ
    let E (j : W) := Qv G (unifList q) j f
    have hne : H.Nonempty := card_pos.mp (by omega)
    rw [TruePin.run,hJ]
    refine le_trans (b := finE H fun _ => ∑ j ∈ s, B * finNormSq T (E j)) ?_
      (finE_const H hne _).le
    refine finE_mono H fun i hi => ?_
    let F (j : W) (x : W → ℕ) := finNormSq (pinned G (unifList q) (s.erase i) x) (E j)
    calc
      _ ≤ finE T (fun x => ∑ j ∈ s.erase i, B * F j x) := by
        apply finE_mono
        intro x hx
        have hxs : x ∈ pinned G (unifList q) s σ := hx
        refine ih (mem_filter.mp hxs).1 ?_ (erase_subset_erase i hH) ?_ ?_
        · rw [TruePin.fix_space (show x ∈ Ω G J from hJ.symm ▸ hxs),hJ,pinned_erase hxs]
        · rw [card_erase_of_mem hi]
          omega
        · rw [card_erase_of_mem (hH hi)]
          omega
      _ = ∑ j ∈ s.erase i, B * finNormSq T (E j) := by
        rw [avg_sum T _ (fun j x => B * F j x)]
        refine sum_congr rfl fun j _ => ?_
        rw [finE_smul]
        exact congrArg (B * ·) (pin_norm i (E j))
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (erase_subset i s)
        fun _ _ _ => mul_nonneg hB (finNormSq_nonneg _ _)

end Endpoint.Slack
