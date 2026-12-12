import Endpoint.HistoryLossAppend

/-! # Feasibility of the projected label on the support of a history -/

namespace Endpoint.History.Frame

variable {V C S : Type*} [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]
  [Fintype S] {t : ℕ} (A : Frame V C) (d : C)

theorem path_project_mem (a : Fin t → V) (y : Trace V C t) (σ : V → C)
    (hσ : σ ∈ A.space) (hp : A.path d a y σ ≠ 0) :
    project d a y σ ∈ (A.finish d a y).space := by
  induction t generalizing A σ with
  | zero => exact hσ
  | succ t ih =>
    rw [path] at hp
    exact ih _ _ _ _ (A.forward (a 0) d (y 0) hσ (left_ne_zero_of_mul hp))
      (right_ne_zero_of_mul hp)

theorem joint_project_mem (j : S ↪ V) (h : Record S V C t) (σ : V → C)
    (hσ : σ ∈ A.space) (hj : A.joint d j h σ ≠ 0) :
    project d (schedule j h) h.2 σ ∈ (A.endFrame d j h).space :=
  A.path_project_mem d _ _ σ hσ (right_ne_zero_of_mul (show
    _ * A.path d (schedule j h) h.2 σ ≠ 0 from hj))

end Endpoint.History.Frame
