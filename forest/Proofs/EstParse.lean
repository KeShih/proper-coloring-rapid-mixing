import Proofs.BitLib
import Targets.Counting

/-!
Reading a counting input. The word `CountInput.word g` consists of the framed graph word,
the sorted lists and the edge factors on the ordered adjacent pairs `i < j`. One program
reads it into generic data: the number of vertices with the adjacency matrix, the sorted
lists as a list of lists of naturals, and the edge factors as a matrix of options. The same
holds for the input `randInput g.word η δ` of the estimator of Proposition 11.4.
-/

set_option autoImplicit false
noncomputable section
open scoped Classical
namespace Forest.BitLib
open Bit

/-- A counting input, encoded by its word. -/
structure RawCount where
  g : CountInput
noncomputable instance : Code RawCount := ⟨fun c => c.g.word⟩

/-- The sorted lists. -/
def parsedLists (g : CountInput) : List (List ℕ) :=
  List.ofFn fun i => (g.L i).sort (· ≤ ·)

/-- Edge factors on the ordered adjacent pairs `i < j`, `none` elsewhere. -/
def parsedBeta (g : CountInput) : List (List (Option ℚ)) :=
  List.ofFn fun i => List.ofFn fun j => if i < j ∧ g.graph.Adj i j then some (g.β i j) else none

def parseCount (g : CountInput) :
    (ℕ × List (List Bool)) × List (List ℕ) × List (List (Option ℚ)) :=
  ((g.n, adjacency g.graph), parsedLists g, parsedBeta g)

/-! Characterization of the parsed data. -/

section Facts
variable (g : CountInput)

@[simp] theorem adjacency_length {n : ℕ} (G : Graph n) : (adjacency G).length = n := by
  simp [adjacency]

@[simp] theorem length_getElem_adjacency {n : ℕ} (G : Graph n) (i : ℕ)
    (hi : i < (adjacency G).length) : ((adjacency G)[i]).length = n := by
  simp [adjacency]

theorem getElem_adjacency {n : ℕ} (G : Graph n) (i j : Fin n) :
    ((adjacency G)[(i : ℕ)]'(by simp))[(j : ℕ)]'(by simp) = decide (G.Adj i j) := by
  simp [adjacency]

theorem getElem?_adjacency {n : ℕ} (G : Graph n) (i j : Fin n) :
    ((adjacency G)[(i : ℕ)]?.getD [])[(j : ℕ)]?.getD false = decide (G.Adj i j) := by
  simp [adjacency]

@[simp] theorem parsedLists_length : (parsedLists g).length = g.n := by
  simp [parsedLists]

theorem getElem_parsedLists (i : Fin g.n) :
    (parsedLists g)[(i : ℕ)]'(by simp) = (g.L i).sort (· ≤ ·) := by
  simp [parsedLists]

theorem getElem?_parsedLists (i : Fin g.n) :
    (parsedLists g)[(i : ℕ)]? = some ((g.L i).sort (· ≤ ·)) := by
  simp [parsedLists]

theorem mem_getElem_parsedLists (i : Fin g.n) (a : ℕ) :
    a ∈ (parsedLists g)[(i : ℕ)]'(by simp) ↔ a ∈ g.L i := by
  rw [getElem_parsedLists, Finset.mem_sort]

theorem length_getElem_parsedLists (i : Fin g.n) :
    ((parsedLists g)[(i : ℕ)]'(by simp)).length = (g.L i).card := by
  rw [getElem_parsedLists, Finset.length_sort]

@[simp] theorem parsedBeta_length : (parsedBeta g).length = g.n := by
  simp [parsedBeta]

@[simp] theorem length_getElem_parsedBeta (i : ℕ) (hi : i < (parsedBeta g).length) :
    ((parsedBeta g)[i]).length = g.n := by
  simp [parsedBeta]

theorem getElem_parsedBeta (i j : Fin g.n) :
    ((parsedBeta g)[(i : ℕ)]'(by simp))[(j : ℕ)]'(by simp) =
      if i < j ∧ g.graph.Adj i j then some (g.β i j) else none := by
  simp [parsedBeta]

theorem getElem?_parsedBeta (i j : Fin g.n) :
    ((parsedBeta g)[(i : ℕ)]?.getD [])[(j : ℕ)]?.getD none =
      if i < j ∧ g.graph.Adj i j then some (g.β i j) else none := by
  simp [parsedBeta]

end Facts

/-! The parts of the word. -/

/-- A raw entry of the edge part of the word. -/
def pa_edgeEntry (g : CountInput) (i j : Fin g.n) : Word :=
  if i < j ∧ g.graph.Adj i j then word (g.β i j) else Word.nil

/-- The edge part of the word, as a matrix of raw entries. -/
def pa_rawEdges (g : CountInput) : List (List Word) :=
  List.ofFn fun i => List.ofFn fun j => pa_edgeEntry g i j

theorem pa_enc_parsedLists (g : CountInput) :
    enc (parsedLists g) = Bit.vec (fun i => Bit.seq (((g.L i).sort (· ≤ ·)).map Bit.nat)) := by
  rw [parsedLists, enc_ofFn]
  rfl

theorem pa_enc_rawEdges (g : CountInput) :
    enc (pa_rawEdges g) = edgeWords g.graph (fun i j => Bit.rat (g.β i j)) := by
  rw [pa_rawEdges, enc_ofFn]
  simp only [enc_ofFn]
  rfl

/-- Decoding of one raw entry: the empty word means "no edge". -/
def pa_entry (d : Word → ℚ) (w : Word) : Option ℚ :=
  bif w.isNil then none else some (d w)

theorem pa_decode_rawEdges {d : Word → ℚ} (hde : ∀ x : ℚ, d (word x) = x) (g : CountInput) :
    (pa_rawEdges g).map (fun row => row.map (pa_entry d)) = parsedBeta g := by
  rw [pa_rawEdges, parsedBeta, List.map_ofFn]
  refine congrArg List.ofFn (funext fun i => ?_)
  rw [Function.comp_apply, List.map_ofFn]
  refine congrArg List.ofFn (funext fun j => ?_)
  rw [Function.comp_apply, pa_edgeEntry]
  by_cases hij : i < j ∧ g.graph.Adj i j
  · rw [if_pos hij, if_pos hij]
    exact congrArg some (hde (g.β i j))
  · rw [if_neg hij, if_neg hij]
    rfl

theorem pa_split (g : CountInput) : Word.unframe g.word = ((Bit.graph g.graph : Word),
    (Bit.vec (fun i => Bit.seq (((g.L i).sort (· ≤ ·)).map Bit.nat)) ++
      edgeWords g.graph (fun i j => Bit.rat (g.β i j)) : Bits)) := by
  rw [CountInput.word, List.append_assoc]
  exact Word.unframe_frame _ _

/-- The edge part of the word, as a raw word. -/
def pa_restWord (g : CountInput) : Word := edgeWords g.graph (fun i j => Bit.rat (g.β i j))

theorem pa_enc_rest (w : Word) (g : CountInput) (e : w = g.word) :
    enc w.unframe.2 = enc (parsedLists g) ++ enc (pa_restWord g) := by
  rw [e, pa_split, pa_enc_parsedLists]
  rfl

/-- Decoding the edge part. -/
theorem pa_decodeEdges : ∃ d : Word → ℚ,
    PT (fun L : List (List Word) => L.map fun row => row.map (pa_entry d)) ∧
      ∀ x : ℚ, d (word x) = x := by
  obtain ⟨d, hd, hde⟩ := Decodes.rat
  have hent : PT (fun w : Word => pa_entry d w) := by
    simp only [pa_entry]
    fun_prop
  have hrow := PT.map (f := fun _ w => pa_entry d w) PT.id
    (hent.comp (g := fun p : List Word × Word => p.2) (by fun_prop))
  have hdec := PT.map (f := fun _ (row : List Word) => row.map (pa_entry d)) PT.id
    (hrow.comp (g := fun p : List (List Word) × List Word => p.2) (by fun_prop))
  exact ⟨d, hdec, hde⟩

theorem pa_rest_rawEdges (g : CountInput) : enc (pa_restWord g) = enc (pa_rawEdges g) :=
  (pa_enc_rawEdges g).symm

section Parser
variable {I α : Type*} [Code α] {orc : I → Option Oracle} {sz : I → ℕ} {u : I → α}
  {v : I → Word} {g : I → CountInput}

/-- The graph part. -/
theorem pa_graph (h : Calc orc sz u v) (e : ∀ i, v i = (g i).word) :
    Calc orc sz u (fun i => ((g i).n, adjacency (g i).graph)) := by
  have h1 : Calc orc sz u (fun i => (v i).unframe.1) :=
    (PT.unframe_fst (α := Word) PT.id).calc h
  have h2 : Calc orc sz u (fun i => RawGraph.mk (g i).n (g i).graph) :=
    h1.out fun i => by
      rw [e i, pa_split]
      rfl
  have h3 := PT.graph.calc h2
  exact h3

/-- The lists, and the rest of the word. -/
theorem pa_lists (h : Calc orc sz u v) (e : ∀ i, v i = (g i).word) :
    Calc orc sz u (fun i => (parsedLists (g i), pa_restWord (g i))) := by
  have h1 : Calc orc sz u (fun i => (v i).unframe.2) :=
    (PT.unframe_snd (α := Word) PT.id).calc h
  have h2 := (Splits.list (β := List ℕ)).calc h1 (x := fun i => parsedLists (g i))
    (r := fun i => pa_restWord (g i)) fun i => pa_enc_rest (v i) (g i) (e i)
  exact h2

/-- The edge factors. -/
theorem pa_edges (h : Calc orc sz u v) (e : ∀ i, v i = (g i).word) :
    Calc orc sz u (fun i => parsedBeta (g i)) := by
  have h1 := (pa_lists h e).snd
  have h2 := h1.out (v' := fun i => pa_rawEdges (g i)) fun i => pa_rest_rawEdges (g i)
  obtain ⟨d, hd, hde⟩ := pa_decodeEdges
  have h3 := hd.calc h2
  exact h3.congr fun i => pa_decode_rawEdges hde (g i)

/-- The parser, for any family of words of counting inputs. -/
theorem pa_calc (h : Calc orc sz u v) (e : ∀ i, v i = (g i).word) :
    Calc orc sz u (fun i => parseCount (g i)) := by
  have h1 := (pa_graph h e).pair ((pa_lists h e).fst.pair (pa_edges h e))
  exact h1

end Parser

/-- The input of the estimator of Proposition 11.4. -/
structure EstIn where
  g : CountInput
  η : ℚ
  δ : ℚ
noncomputable instance : Code EstIn := ⟨fun a => randInput a.g.word a.η a.δ⟩

theorem pa_word_estIn (a : EstIn) : word a = randInput a.g.word a.η a.δ := rfl

theorem pa_word_rawCount (c : RawCount) : word c = c.g.word := rfl

/-- Stated before `PT.parseCount`: inside a declaration named `PT.*`, the identifier
`parseCount` would otherwise resolve to the theorem `PT.parseCount`. -/
theorem PT.parseEst : PT (fun a : EstIn => (parseCount a.g, a.η, a.δ)) := by
  have h0 : PT (fun a : EstIn => BitLib.word a) := PT.id.word
  have h := Calc.randInput h0 (w := fun i : Option Oracle × EstIn => i.2.g.word)
    (ε := fun i : Option Oracle × EstIn => i.2.η) (δ := fun i : Option Oracle × EstIn => i.2.δ)
    fun i => pa_word_estIn i.2
  have h1 := pa_calc (g := fun i : Option Oracle × EstIn => i.2.g) h.fst fun _ => rfl
  have h2 := h1.pair h.snd
  exact h2

theorem PT.parseCount : PT (fun c : RawCount => parseCount c.g) := by
  have h0 : PT (fun c : RawCount => BitLib.word c) := PT.id.word
  have h1 := pa_calc (g := fun i : Option Oracle × RawCount => i.2.g) h0
    fun i => pa_word_rawCount i.2
  exact h1

end Forest.BitLib
