import Proofs.EstSteps

/-!
# Est: input-size bookkeeping (target (1), stage 1)

Reusable lower bounds on the length of the standard encodings of
`Targets/Machine.lean`, and their consequence for `CountInput`:

* `frame_length`, `length_le_seq`, `sum_length_le_seq`: a self-delimiting
  block is longer than its payload, and a sequence is longer than the number
  of its items and than the total length of its items;
* `card_le_vec_length`, `sum_le_vec_length`, `n_le_graph_length`: an
  `n`-indexed vector, in particular an adjacency matrix, has length at least
  `n`;
* `n_le_word`, `Q_le_word`, `activeEdges_card_le`, `N_le_word`: every part of
  `N = n + |E| + Q + 2` is polynomial in the length of the instance word.

These are the lemmas every bit-complexity target needs in order to compare an
instance parameter with the length of its encoding.
-/

set_option autoImplicit false
noncomputable section
open scoped Classical
namespace Forest.Est
open Forest Forest.Estimator

/-! ### Lengths of the standard encodings. -/

theorem frame_length (s : Bit.Bits) : (Bit.frame s).length = 2 * s.length + 1 := by
  unfold Bit.frame
  simp [List.length_append]
  ring

theorem one_le_frame_length (s : Bit.Bits) : 1 ≤ (Bit.frame s).length := by
  rw [frame_length]; omega

/-- A `flatMap frame` is longer than the number of blocks. -/
theorem length_le_flatMap_frame (xs : List Bit.Bits) :
    xs.length ≤ (xs.flatMap Bit.frame).length := by
  induction xs with
  | nil => simp
  | cons a as ih =>
    rw [List.flatMap_cons, List.length_append, List.length_cons, frame_length]
    omega

/-- A `flatMap frame` is longer than the total payload. -/
theorem sum_length_le_flatMap_frame (xs : List Bit.Bits) :
    (xs.map List.length).sum ≤ (xs.flatMap Bit.frame).length := by
  induction xs with
  | nil => simp
  | cons a as ih =>
    rw [List.flatMap_cons, List.length_append, frame_length, List.map_cons, List.sum_cons]
    omega

theorem seq_length (xs : List Bit.Bits) :
    (Bit.seq xs).length
      = (Bit.nat xs.length).length + (xs.flatMap Bit.frame).length := by
  unfold Bit.seq
  simp [List.length_append]

theorem length_le_seq (xs : List Bit.Bits) : xs.length ≤ (Bit.seq xs).length := by
  rw [seq_length]
  have := length_le_flatMap_frame xs
  omega

theorem sum_length_le_seq (xs : List Bit.Bits) :
    (xs.map List.length).sum ≤ (Bit.seq xs).length := by
  rw [seq_length]
  have := sum_length_le_flatMap_frame xs
  omega

/-- An `n`-indexed vector has length at least `n`. -/
theorem card_le_vec_length {n : ℕ} (f : Fin n → Bit.Bits) :
    n ≤ (Bit.vec f).length := by
  have h := length_le_seq (List.ofFn f)
  rw [List.length_ofFn] at h
  exact h

/-- An `n`-indexed vector is longer than the total length of its entries. -/
theorem sum_le_vec_length {n : ℕ} (f : Fin n → Bit.Bits) :
    (∑ i, (f i).length) ≤ (Bit.vec f).length := by
  have h := sum_length_le_seq (List.ofFn f)
  rwa [List.map_ofFn, Function.comp_def, List.sum_ofFn] at h

/-- The encoded adjacency matrix already has length at least `n`. -/
theorem n_le_graph_length {n : ℕ} (G : Graph n) : n ≤ (Bit.graph G).length := by
  unfold Bit.graph
  have h := card_le_vec_length (n := n) (fun i => Bit.vec fun j => [decide (G.Adj i j)])
  simp only [List.length_append]
  omega

/-! ### The parameters of a counting instance against its word. -/

theorem n_le_word (g : CountInput) : g.n ≤ g.word.length := by
  have h := n_le_graph_length g.graph
  unfold CountInput.word
  simp only [List.length_append, frame_length]
  have hg : (graphWord g.toNetwork).length = (Bit.graph g.graph).length := rfl
  omega

theorem Q_le_word (g : CountInput) : g.Q ≤ g.word.length := by
  have h1 : g.Q ≤ ∑ i, (g.L i).card := by
    unfold CountInput.Q
    simpa using Finset.card_biUnion_le (s := (Finset.univ : Finset (Fin g.n))) (t := g.L)
  have h2 : ∀ i : Fin g.n, (g.L i).card
      ≤ (Bit.seq (((g.L i).sort (· ≤ ·)).map Bit.nat)).length := by
    intro i
    have h := length_le_seq (((g.L i).sort (· ≤ ·)).map Bit.nat)
    simpa [Finset.length_sort] using h
  have h3 : (∑ i, (g.L i).card)
      ≤ ∑ i : Fin g.n, (Bit.seq (((g.L i).sort (· ≤ ·)).map Bit.nat)).length :=
    Finset.sum_le_sum fun i _ => h2 i
  have h4 := sum_le_vec_length (fun i : Fin g.n => Bit.seq (((g.L i).sort (· ≤ ·)).map Bit.nat))
  unfold CountInput.word
  simp only [List.length_append]
  omega

theorem activeEdges_card_le (g : CountInput) : g.activeEdges.card ≤ g.n * g.n := by
  unfold CountInput.activeEdges edges
  calc (Finset.univ.filter fun e : Fin g.n × Fin g.n => e.1 < e.2 ∧ g.graph.Adj e.1 e.2).card
      ≤ (Finset.univ : Finset (Fin g.n × Fin g.n)).card := Finset.card_le_univ _
    _ = g.n * g.n := by simp

theorem self_le_sq (k : ℕ) : k ≤ k * k := by
  rcases Nat.eq_zero_or_pos k with h | h
  · simp [h]
  · exact Nat.le_mul_of_pos_left _ h

/-- `N = n + |E| + Q + 2 ≤ 3·|word|² + 2`. -/
theorem N_le_word (g : CountInput) : g.N ≤ 3 * g.word.length ^ 2 + 2 := by
  have hn := n_le_word g
  have hQ := Q_le_word g
  have hE := activeEdges_card_le g
  have hsq := self_le_sq g.word.length
  have hnn : g.n * g.n ≤ g.word.length * g.word.length := Nat.mul_le_mul hn hn
  have hEW : g.activeEdges.card ≤ g.word.length * g.word.length := le_trans hE hnn
  show g.n + g.activeEdges.card + g.Q + 2 ≤ 3 * g.word.length ^ 2 + 2
  calc g.n + g.activeEdges.card + g.Q + 2
      ≤ g.word.length * g.word.length + g.word.length * g.word.length
          + g.word.length * g.word.length + 2 :=
        Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (le_trans hn hsq) hEW)
          (le_trans hQ hsq)) (le_refl 2)
    _ = 3 * g.word.length ^ 2 + 2 := by ring

end Forest.Est
