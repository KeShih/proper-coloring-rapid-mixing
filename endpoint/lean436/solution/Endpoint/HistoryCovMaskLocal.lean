import Endpoint.HistoryCovMaskLocalDefs
import Endpoint.HistoryCovMaskLocalSupport

/-! # The score of a successful report ignores its tested slots -/

open Finset ColoringFiveQuarters
noncomputable section
namespace Endpoint

open ReportLaw Thinning JointReport

variable {V C W : Type*} [DecidableEq V] [Fintype V] [Fintype C] [DecidableEq C]
    [Fintype W] {s : Finset V} {ρ : ℝ}

namespace JointReport.Draw

variable (D : Draw s ρ W) (r : Finset V)
    {x x' : V → Option C} (w : W) {n : ℕ}

omit [Fintype V] [Fintype C] in
private lemma checks_eq {Q : Finset V} {y : Index V C}
    (h : ∀ v ∈ Q, x v = x' v) (hy : ∀ v, v ∉ Q → tests y v = .any) :
    (∀ v, (tests y v).check (x v) = true) ↔ (∀ v, (tests y v).check (x' v) = true) := by
  apply forall_congr'
  intro v
  by_cases hv : v ∈ Q
  · rw [h v hv]
  · rw [hy v hv]
    rfl

theorem M_eq_of_agree (h : ∀ v ∈ D.Q w, x v = x' v) : D.M x w = D.M x' w := by
  funext y
  by_cases hy : fullWeight s (7/8) (D.Q w) y = 0
  · simp [M,fullMass,hy]
  simp only [M,fullMass,checks_eq h (y := y) (fun _ hv => fullWeight_any hy hv)]

theorem U_eq_of_agree (k : ℕ) (h : ∀ v ∈ D.R w k, x v = x' v) :
    D.U x r w k = D.U x' r w k := by
  funext y
  by_cases hy : restrictedWeight s ρ r (D.R w k) y = 0
  · simp [U,restrictedMass,hy]
  simp only [U,restrictedMass,checks_eq h (y := y) (fun _ hv => restrictedWeight_any hy hv)]

theorem reads_max (n : ℕ) (a : ℝ) :
    D.Reads n (fun x : V → Option C => fun w => max (Masks.total (D.U x r w) n) a) := by
  intro w _ x x' he
  simp only [Masks.total,D.U_eq_of_agree r w n he]

theorem K_pass_local (g : Index V C → ℝ) (Z : (V → Option C) → W → ℝ)
    (hd : D.Separated n) (hz : D.Reads n Z) (y : Index V C)
    (hx : ∀ v, (tests y v).check (x v) = true)
    (hx' : ∀ v, (tests y v).check (x' v) = true)
    (he : ∀ v, tests y v = .any → x v = x' v) :
    D.K x r g (Z x) n y = D.K x' r g (Z x') n y := by
  unfold K Masks.score Masks.avg
  refine sum_congr rfl fun w _ => ?_
  by_cases hw : D.μ w = 0
  · simp [hw]
  apply congrArg (D.μ w * ·)
  unfold Masks.term
  refine sum_congr rfl fun j hj => ?_
  have hr : D.U x r w j y / mass s x y = D.U x' r w j y / mass s x' y :=
    (restricted_ratios s ρ x r (D.R w j) y hx).1.trans
      (restricted_ratios s ρ x' r (D.R w j) y hx').1.symm
  rw [hr]
  by_cases hu : restrictedWeight s ρ r (D.R w j) y = 0
  · simp [U,restrictedMass,hu]
  have hs {P : Finset V} (hp : Disjoint P (D.R w j)) : ∀ v ∈ P, x v = x' v :=
    fun v hv => he v (restrictedWeight_any hu (disjoint_left.mp hp hv))
  obtain ⟨hq,hn,hk⟩ := hd w hw j (mem_range.mp hj)
  rw [D.M_eq_of_agree w (hs hq),hz w hw x x' (hs hn)]
  congr 1
  refine prod_congr rfl fun k h => ?_
  rw [Masks.total,Masks.total,D.U_eq_of_agree r w k (hs (hk k (mem_range.mp h)))]

theorem H_pass_local (g : Index V C → ℝ) (Z : (V → Option C) → W → ℝ)
    (p : (V → Option C) → Index V C → ℝ) (reg : (V → Option C) → Bool)
    (hd : D.Separated n) (hz : D.Reads n Z) (y : Index V C)
    (hx : ∀ v, (tests y v).check (x v) = true)
    (hx' : ∀ v, (tests y v).check (x' v) = true)
    (he : ∀ v, tests y v = .any → x v = x' v) :
    D.H x r g (Z x) n (p x) (reg x) y = D.H x' r g (Z x') n (p x') (reg x') y := by
  by_cases hy : y = base
  · subst y
    exact congrArg (fun u => D.H u r g (Z u) n (p u) (reg u) base)
      (funext fun v => he v rfl)
  simp [H,Masks.correction,hy,D.K_pass_local r g Z hd hz y hx hx' he]

end JointReport.Draw

namespace History.Frame

variable (A : Frame V C) (d : C) (F : (V → C) → ℝ) (i : V)
    (D : Draw (A.original i) ρ W) (reg : (V → Option C) → Bool)
    (Z : (V → Option C) → W → ℝ) (n : ℕ)

theorem drawScore_pass_local (hd : D.Separated n) (hz : D.Reads n Z)
    (y : Index V C) (σ τ : ↥A.space)
    (hs : A.likelihood i y σ.val ≠ 0) (ht : A.likelihood i y τ.val ≠ 0)
    (he : ∀ k, A.graph.Adj i k → tests y k = .any → σ.val k = τ.val k) :
    A.drawScore d F i D reg Z n y (outcome i d (some y) σ.val) =
    A.drawScore d F i D reg Z n y (outcome i d (some y) τ.val) := by
  rw [A.drawScore_local d F i D reg Z n y _ σ.val (fun k hk => by
    simp [outcome,Erasure.project,recolor,hk.ne.symm]),
    A.drawScore_local d F i D reg Z n y (outcome i d (some y) τ.val) τ.val (fun k hk => by
    simp [outcome,Erasure.project,recolor,hk.ne.symm])]
  have pass (z : V → C) (h : A.likelihood i y z ≠ 0) :
      ∀ v, (tests y v).check (slots (A.memo i) A.graph i z v) = true := by
    by_contra hn
    apply h
    rw [likelihood,chance_eq,ReportLaw.mass,if_neg hn,zero_div]
  have hag (k : V) (hk : tests y k = .any) :
      slots (A.memo i) A.graph i σ.val k = slots (A.memo i) A.graph i τ.val k := by
    by_cases ha : A.graph.Adj i k
    · simp [slots,ha,he k ha hk]
    simp [slots,ha]
  exact D.H_pass_local (A.graph.neighborFinset i) _ Z
    (fun x z => ReportLaw.mass (A.original i) x z / ((Reports.legal (A.original i) x).card : ℝ))
    reg hd hz y (pass _ hs) (pass _ ht) hag

end History.Frame
end Endpoint
end
