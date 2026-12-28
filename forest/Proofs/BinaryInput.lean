import Proofs.BinaryBounds
import Proofs.EstMGraph

/-! Polynomial preprocessing for the binary palette. All constructed lists
have length bounded by the input length and the unary accuracy parameter.
The large-palette branch works directly with binary powers. -/

set_option autoImplicit false
noncomputable section
open scoped Classical
namespace Forest.Binary
open BitLib Est

instance : Code PaletteInput := ⟨ordinary.input⟩

private theorem decode : PT (fun g : PaletteInput => ((⟨g.n, g.graph⟩ : RawGraph), g.q)) :=
  PT.recode fun _ => rfl

theorem q_pt : PT (fun g : PaletteInput => g.q) := decode.snd

theorem graph_pt : PT (fun g : PaletteInput => (g.n, adjacency g.graph)) := by
  exact PT.graph.comp (g := fun g : PaletteInput => (⟨g.n, g.graph⟩ : RawGraph)) decode.fst

theorem n_unary : PT (fun g : PaletteInput => Word.unary g.n) :=
  PT.unary graph_pt.fst (PT.unary_size graph_pt.snd) fun g => by
    rw [Word.len_unary]
    simpa only [adjacency_length] using length_le_size (adjacency g.graph)

theorem power_pt : PT (fun g : PaletteInput => (g.q : ℚ) ^ g.n) :=
  PT.rat_pow (PT.natCast_rat q_pt) graph_pt.fst n_unary fun g => by simp

abbrev Args := PaletteInput × Word

/-- Only the graph is needed to count possible collisions. The list and
factor tables in the input of `cActive` can both be empty. -/
theorem edge_pt : PT (fun g : PaletteInput => (edges g.graph).card) := by
  have hd : PT (fun g : PaletteInput => ((((g.n, adjacency g.graph), [], []), 0, 0) : CData)) :=
    (graph_pt.prodMk (PT.const _)).prodMk (PT.const _)
  exact (PT.length (mg_cActive_comp hd)).congr fun g =>
    cActive_length ⟨full g, 0, 0⟩

theorem big_pt {α : Type} [Code α] {f : α → PaletteInput} {η : α → ℚ}
    (hf : PT f) (he : PT η) : PT (fun a : α => decide (big (f a) (η a))) := by
  have hm : PT (fun a : α => ((edges (f a).graph).card : ℚ)) := PT.natCast_rat (edge_pt.comp hf)
  have hq : PT (fun a : α => ((f a).q : ℚ)) := PT.natCast_rat (q_pt.comp hf)
  unfold big
  fun_prop

def cap (a : Args) := min a.1.q (cutoff a.1.n a.2.len)

def expand (a : Args) : CountInput := full ⟨a.1.toNetwork, cap a⟩

theorem expand_eq (g : PaletteInput) {η : ℚ} (hη : unitError η) (h : ¬ big g η) :
    expand (g, Word.unary ⌈1 / η⌉₊) = full g := by
  unfold expand cap
  simp only [Word.len_unary, min_eq_left (below g hη h)]

private theorem cap_unary : PT (fun a : Args => Word.unary (cap a)) := by
  have hn : PT (fun a : Args => a.1.n) := graph_pt.fst.comp (PT.fst PT.id)
  have hq : PT (fun a : Args => a.1.q) := q_pt.comp (PT.fst PT.id)
  have hc : PT cap := by
    change PT (fun a : Args => min a.1.q (2 * (a.1.n * a.1.n) * a.2.len))
    fun_prop
  have hn' : PB (fun a : Args => size a) (fun a => a.1.n) :=
    (PT.comp n_unary (g := fun a : Args => a.1) (PT.fst PT.id)).size_le.mono fun a => by
      simp [size_word]
  have hl : PB (fun a : Args => size a) (fun a => a.2.len) :=
    (PT.snd (PT.id (α := Args))).size_le
  have hp : PB (fun a : Args => size a) cap :=
    (((PB.const 2).mul (hn'.mul hn')).mul hl).mono fun _ => min_le_right _ _
  exact Calc.unary hc (hp.comap Prod.snd)

private theorem lists_pt : PT (fun a : Args => parsedLists (expand a)) := by
  have hn : PT (fun a : Args => a.1.n) := graph_pt.fst.comp (PT.fst PT.id)
  have hl : PT (fun a : Args => List.range (cap a)) :=
    (PT.range_len cap_unary).congr fun a => by simp
  have hw : PT (fun a : Args => Word.unary a.1.n) := n_unary.comp (PT.fst PT.id)
  exact (PT.replicate hn hl hw fun _ => by simp).congr fun a => by
    simp [parsedLists, expand, full, List.ofFn_const, Finset.sort_range]

private def zeroMatrix (A : List (List Bool)) : List (List (Option ℚ)) :=
  (List.range A.length).map fun i => (List.range A.length).map fun j =>
    if i < j ∧ ((A[i]?.getD [])[j]?.getD false) = true then some 0 else none

private theorem zeroMatrix_pt : PT zeroMatrix := by
  change PT (fun A : List (List Bool) => (List.range A.length).map fun i =>
    (List.range A.length).map fun j =>
      if i < j ∧ ((A[i]?.getD [])[j]?.getD false) = true then some (0 : ℚ) else none)
  fun_prop

private theorem matrix_eq (a : Args) :
    zeroMatrix (adjacency a.1.graph) = parsedBeta (expand a) := by
  simp only [zeroMatrix, adjacency_length, parsedBeta, expand, full]
  apply List.ext_getElem
  · simp
  intro i hi hi'
  have hin : i < a.1.n := by simpa using hi
  apply List.ext_getElem
  · simp
  intro j hj hj'
  have hjn : j < a.1.n := by simpa using hj
  simp [adjacency, hin, hjn]
  rfl

theorem parse_pt : PT (fun a : Args => parseCount (expand a)) := by
  have hg : PT (fun a : Args => (a.1.n, adjacency a.1.graph)) :=
    graph_pt.comp (PT.fst PT.id)
  have hb := (PT.comp zeroMatrix_pt (g := fun a : Args => adjacency a.1.graph) hg.snd).congr
    (f' := fun a => parsedBeta (expand a)) matrix_eq
  exact hg.prodMk (lists_pt.prodMk hb)

end Forest.Binary
