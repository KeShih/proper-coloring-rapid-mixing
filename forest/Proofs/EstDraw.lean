import Targets.Estimator

/-!
# Est: generic positivity for `Draw` computations

`Draw α = StateT Bits Option α`.  We record two reusable facts about any
successful run:

* `bind_run_some`: a `>>=` that succeeds factors through successful runs of
  both halves;
* `mapM_run_forall`: every entry produced by a successful `List.mapM` run
  satisfies any predicate preserved by the step function.

These let us propagate nonnegativity through the estimator's monadic pipeline
without tracking the random tape.
-/

set_option autoImplicit false
noncomputable section
open scoped Classical
namespace Forest.Est
open Forest Forest.Estimator

/-- A successful monadic bind run decomposes into successful runs of its parts. -/
theorem bind_run_some {α β : Type} (m : Draw α) (f : α → Draw β)
    {w : Bit.Bits} {b : β} {w' : Bit.Bits}
    (h : (m >>= f).run w = some (b, w')) :
    ∃ (a : α) (w2 : Bit.Bits), m.run w = some (a, w2) ∧ (f a).run w2 = some (b, w') := by
  rw [StateT.run_bind] at h
  rw [show (m.run w >>= fun p => (f p.1).run p.2)
      = (m.run w).bind (fun p => (f p.1).run p.2) from rfl,
     Option.bind_eq_some_iff] at h
  obtain ⟨p, hp1, hp2⟩ := h
  obtain ⟨a, w2⟩ := p
  exact ⟨a, w2, hp1, hp2⟩

/-- A successful `pure` run reveals its value. -/
theorem pure_run_some {α : Type} {a b : α} {w w' : Bit.Bits}
    (h : (pure a : Draw α).run w = some (b, w')) : b = a := by
  rw [StateT.run_pure] at h
  simp at h
  exact h.1.symm

/-- Every entry of a successfully-run `mapM` satisfies a predicate that the step
function guarantees. -/
theorem mapM_run_forall {α β : Type} (f : α → Draw β) (P : β → Prop)
    (hf : ∀ a w b w', (f a).run w = some (b, w') → P b) :
    ∀ (xs : List α) (w : Bit.Bits) (ys : List β) (w' : Bit.Bits),
      (xs.mapM f).run w = some (ys, w') → ∀ y ∈ ys, P y := by
  intro xs
  induction xs with
  | nil =>
    intro w ys w' h y hy
    rw [List.mapM_nil, StateT.run_pure] at h
    simp at h
    rw [h.1] at hy
    simp at hy
  | cons a as ih =>
    intro w ys w' h y hy
    rw [List.mapM_cons] at h
    obtain ⟨b, w2, hfa, hrest⟩ := bind_run_some _ _ h
    obtain ⟨bs, w3, hmas, hpure⟩ := bind_run_some _ _ hrest
    have hys : y = b ∨ y ∈ bs := by
      have := pure_run_some hpure
      rw [this] at hy
      exact List.mem_cons.mp hy
    rcases hys with h1 | h2
    · rw [h1]; exact hf a w b w2 hfa
    · exact ih w2 bs w3 hmas y h2

end Forest.Est
