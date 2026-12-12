import ColoringFiveQuarters.Consequences

/-! # Uniform tickets from a fixed budget of bits

Give each random draw its own block of B bits. Interpret the block as a
number less than M = 2^B, discard the incomplete last group of D, and
reduce modulo D. Count a rejected block as failure of the entire run.
The good tapes still retain all but T D / M of the ideal success probability.
-/

open scoped Classical

namespace SpareOne

variable {D M T B : ℕ}

/-- Fraction of the uniform tapes of length T over an alphabet of size D. -/
noncomputable def ticketProb (E : (Fin T → Fin D) → Prop) : ℝ :=
  (Fintype.card {x // E x} : ℝ) / (D : ℝ)^T

/-- Success requires avoiding every rejection and passing the test on residues. -/
def ticketSuccess (hd : 0 < D) (E : (Fin T → Fin D) → Prop)
    (u : Fin T → Fin M) : Prop :=
  (∀ i, (u i).val < D * (M / D)) ∧ E (fun i => ⟨(u i).val % D, Nat.mod_lt _ hd⟩)

/-- Encode a ticket and a group number in a single block. -/
private def packTicket (x : Fin D) (j : Fin (M / D)) : Fin M :=
  ⟨x.val + D * j.val, by
    calc
      _ < D + D * j.val := Nat.add_lt_add_right x.isLt _
      _ = D * (j.val + 1) := by rw [Nat.mul_succ, Nat.add_comm]
      _ ≤ D * (M / D) := Nat.mul_le_mul_left _ j.isLt
      _ ≤ M := Nat.mul_div_le _ _⟩

private theorem pack_residue (x : Fin D) (j : Fin (M / D)) :
    (packTicket x j).val % D = x.val := by
  exact (Nat.add_mul_mod_self_left _ _ _).trans (Nat.mod_eq_of_lt x.isLt)

private theorem pack_group (hd : 0 < D) (x : Fin D) (j : Fin (M / D)) :
    (packTicket x j).val / D = j.val := by
  simp [packTicket, Nat.add_mul_div_left _ _ hd, Nat.div_eq_of_lt x.isLt]

theorem ticket_count (hd : 0 < D) (E : (Fin T → Fin D) → Prop) :
    Fintype.card {x // E x} * (M / D)^T ≤
      Fintype.card {u // ticketSuccess (M := M) hd E u} := by
  let F : {x // E x} × (Fin T → Fin (M / D)) →
      {u // ticketSuccess (M := M) hd E u} := fun a =>
    ⟨fun i => packTicket (a.1.val i) (a.2 i), by
      constructor
      · intro i
        calc
          _ < D + D * (a.2 i).val := Nat.add_lt_add_right (a.1.val i).isLt _
          _ = D * ((a.2 i).val + 1) := by rw [Nat.mul_succ, Nat.add_comm]
          _ ≤ D * (M / D) := Nat.mul_le_mul_left _ (a.2 i).isLt
      · convert a.1.property using 1
        exact funext fun i => Fin.ext (pack_residue _ _)⟩
  have inj : Function.Injective F := by
    intro a b h
    have eq (i : Fin T) : packTicket (a.1.val i) (a.2 i) =
        packTicket (b.1.val i) (b.2 i) := congrFun (congrArg Subtype.val h) i
    apply Prod.ext
    · apply Subtype.ext
      exact funext fun i => Fin.ext (by rw [← pack_residue _ (a.2 i), eq, pack_residue])
    · exact funext fun i => Fin.ext (by rw [← pack_group hd (a.1.val i), eq, pack_group hd])
  simpa only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin] using
    Fintype.card_le_of_injective F inj

theorem ticket_bound (hd : 0 < D) (hm : 0 < M) (E : (Fin T → Fin D) → Prop) :
    ticketProb E - (T : ℝ) * D / M ≤ ticketProb (ticketSuccess (M := M) hd E) := by
  have hd' : (0 : ℝ) < D := by positivity
  have hm' : (0 : ℝ) < M := by positivity
  have he : 0 ≤ ticketProb E := by unfold ticketProb; positivity
  have he' : ticketProb E ≤ 1 := by
    apply (div_le_one (by positivity : 0 < (D : ℝ)^T)).mpr
    have h := Fintype.card_subtype_le E
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin] at h
    exact_mod_cast h
  let a : ℝ := D * ((M / D : ℕ) : ℝ) / M
  have ha : 0 ≤ a := by unfold a; positivity
  have hl : 1 - (D : ℝ) / M ≤ a := by
    unfold a
    rw [← div_self hm'.ne', ← sub_div]
    apply div_le_div_of_nonneg_right _ hm'.le
    apply sub_le_iff_le_add.mpr
    have hn := Nat.mod_add_div M D
    have ht := Nat.mod_lt M hd
    exact_mod_cast (show M ≤ D * (M / D) + D by omega)
  have hpow : 1 - (T : ℝ) * D / M ≤ a^T := by
    have hp := one_add_mul_le_pow (show -2 ≤ a - 1 by linarith) T
    rw [show 1 + (a - 1) = a by ring] at hp
    rw [mul_div_assoc]
    exact le_trans (by nlinarith [mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α := ℝ) T)]) hp
  calc
    _ ≤ ticketProb E * (1 - (T : ℝ) * D / M) := by
      rw [mul_sub, mul_one]
      exact sub_le_sub_left (mul_le_of_le_one_left (by positivity) he') _
    _ ≤ ticketProb E * a^T := mul_le_mul_of_nonneg_left hpow he
    _ = (Fintype.card {x // E x} : ℝ) * ((M / D : ℕ) : ℝ)^T / (M : ℝ)^T := by
      unfold a ticketProb
      rw [div_pow, mul_pow]
      field_simp
    _ ≤ ticketProb (ticketSuccess hd E) := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact_mod_cast ticket_count (M := M) hd E

theorem fair_ticket_bound (hd : 0 < D) (E : (Fin T → Fin D) → Prop) :
    ticketProb E - (T : ℝ) * D / (2^B : ℕ) ≤
      ticketProb (ticketSuccess (M := 2^B) hd E) :=
  ticket_bound hd (by positivity) E

end SpareOne
