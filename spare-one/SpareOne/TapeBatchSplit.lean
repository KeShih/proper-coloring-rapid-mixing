import SpareOne.Tickets

/-! # Split an ideal uniform tape into labeled walk trajectories -/

open scoped Classical

namespace SpareOne

/-- Break a flat tape into a row-major batch with t tickets per trajectory. -/
def splitTape (m N t D : ℕ) :
    (Fin (m * N * t) → Fin D) ≃ (Fin m × Fin N → Fin t → Fin D) :=
  (Equiv.arrowCongr (finProdFinEquiv.symm.trans
    (Equiv.prodCongr finProdFinEquiv.symm (Equiv.refl _))) (Equiv.refl _)).trans
      (Equiv.curry _ _ _)

/-- Cast a tape of the prescribed length before splitting it. -/
def splitTapeAt {m N t D T : ℕ} (hT : T = m * N * t) :
    (Fin T → Fin D) ≃ (Fin m × Fin N → Fin t → Fin D) :=
  (Equiv.arrowCongr (finCongr hT) (Equiv.refl _)).trans (splitTape m N t D)

/-- Uniformity of the input tape induces the exact product law on the batch. -/
theorem ticketProb_splitTape {m N t D T : ℕ} (hT : T = m * N * t)
    (E : (Fin m × Fin N → Fin t → Fin D) → Prop) :
    ticketProb (fun w : Fin T → Fin D => E (splitTapeAt hT w)) =
      (∑ v : Fin m × Fin N → Fin t → Fin D, if E v then (1 : ℝ) else 0) /
        (Fintype.card (Fin t → Fin D) : ℝ)^(m * N) := by
  unfold ticketProb
  rw [Fintype.card_subtype, Finset.natCast_card_filter,
    Equiv.sum_comp (splitTapeAt (D := D) hT) (fun v => if E v then (1 : ℝ) else 0)]
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Nat.cast_pow,
    hT, mul_comm (m * N) t, pow_mul]

end SpareOne
