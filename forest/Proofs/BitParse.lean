import Proofs.BitRatList
import Targets.Complexity

/-!
Parsing. The project often writes two words after each other without framing the
first one. `Glued β` is the type of an object followed by an arbitrary word, and
`Splits β` says that the two parts can be separated in polynomial time. This holds for
all self-delimiting encodings: bits, naturals, integers, rationals, lists and pairs.
The last section reads the standard instances: counting inputs with their precision
parameters, 3-CNF formulas, configurations and graphs.
-/

set_option autoImplicit false
set_option linter.unusedVariables false
namespace Forest.BitLib
open Bit Function

variable {I α β γ σ : Type*} [Code α] [Code β] [Code γ] [Code σ]
variable {orc : I → Option Oracle} {sz : I → ℕ}

/-- An object followed by a word, without a separator. -/
structure Glued (β : Type*) where
  fst : β
  snd : Word
instance : Code (Glued β) := ⟨fun p => enc p.1 ++ enc p.2⟩

theorem enc_glued (p : Glued β) : enc p = enc p.1 ++ enc p.2 := rfl

/-- The encoding of `β` can be recognized as a prefix. -/
def Splits (β : Type*) [Code β] : Prop := PT (fun p : Glued β => (p.1, p.2))

theorem Splits.calc (h : Splits β) {u : I → α} {v : I → γ} (hv : Calc orc sz u v) {x : I → β}
    {r : I → Word} (e : ∀ i, enc (v i) = enc (x i) ++ enc (r i)) :
    Calc orc sz u (fun i => (x i, r i)) :=
  PT.calc h (v := fun i => (⟨x i, r i⟩ : Glued β)) (hv.out e)

theorem Splits.pt (h : Splits β) {v : α → γ} (hv : PT v) {x : α → β} {r : α → Word}
    (e : ∀ a, enc (v a) = enc (x a) ++ enc (r a)) : PT (fun a => (x a, r a)) :=
  Splits.calc h hv fun i => e i.2

namespace Splits

theorem raw : PT (fun p : Glued β => word p) := PT.id.word

theorem bool : Splits Bool :=
  (raw.whd.prodMk raw.wtail).congr fun p => rfl

theorem unit : Splits Unit :=
  ((PT.const ()).prodMk raw).congr fun p => rfl

theorem nat : Splits ℕ := by
  have h : PT (fun p : Glued ℕ => (digits p.1, p.2)) := PT.of_enc raw fun p => rfl
  exact (h.fst.val.prodMk h.snd).congr fun p => by simp

theorem pair (h : Splits γ) : Splits (β × γ) := by
  have h1 : PT (fun p : Glued (β × γ) => (p.1.1, word (Glued.mk p.1.2 p.2))) :=
    PT.of_enc raw fun p => by
      rw [enc_word', enc_pair, enc_word', enc_glued, enc_glued, ← List.append_assoc]; rfl
  have h2 := h.pt h1.snd (x := fun p => p.1.2) (r := fun p => p.2) fun p => rfl
  exact ((h1.fst.prodMk h2.fst).prodMk h2.snd).congr fun p => rfl

/-- Types whose encodings consist of parts that can be split one after the other. -/
theorem of_parts {f : β → γ} {g : γ → β} (hγ : Splits γ) (hg : PT g)
    (e : ∀ b, enc b = enc (f b)) (hgf : ∀ b, g (f b) = b) : Splits β := by
  have h1 := hγ.pt (raw (β := β)) (x := fun p => f p.1) (r := fun p => p.2) fun p => by
    rw [← e]; rfl
  exact ((hg.comp h1.fst).prodMk h1.snd).congr fun p => by rw [hgf]

theorem int : Splits ℤ := by
  have h1 : PT (fun p : Glued ℤ => decide (p.1 < 0)) := raw.whd.congr fun p => rfl
  have h2 := nat.pt raw.wtail (x := fun p : Glued ℤ => p.1.natAbs) (r := fun p => p.2)
    fun p => rfl
  exact ((h1.signed h2.fst).prodMk h2.snd).congr fun p => by rw [signed_self]

theorem rat : Splits ℚ := by
  have h1 : PT (fun p : Glued ℚ => decide (p.1.num < 0)) := raw.whd.congr fun p => rfl
  have h2 := nat.pt raw.wtail (x := fun p : Glued ℚ => p.1.num.natAbs)
    (r := fun p => word (Glued.mk p.1.den p.2)) fun p => List.append_assoc _ _ _
  have h3 := nat.pt h2.snd (x := fun p : Glued ℚ => p.1.den) (r := fun p => p.2) fun p => rfl
  exact (((h1.signed h2.fst).mkRat h3.fst).prodMk h3.snd).congr fun p => by
    rw [signed_self, Rat.mkRat_self]

theorem list : Splits (List β) := by
  have h1 := nat.pt (raw (β := List β)) (x := fun p => p.1.length)
    (r := fun p => (body p.1).append p.2) fun p => by
      rw [enc_word', enc_glued, enc_list_eq]
      exact List.append_assoc _ _ _
  let I := Option Oracle × Glued (List β)
  let s : I → ℕ → ℕ × Word × List β := fun i k =>
    (i.2.1.length - k, (body (i.2.1.drop k)).append i.2.2, (i.2.1.take k).reverse)
  have hlen : ∀ p : Glued (List β), size p = size p.1 + size p.2 := fun p => by
    change (enc p.1 ++ enc p.2).length = _
    rw [List.length_append]
  suffices h : Calc (I := I) Prod.fst (fun i => size i.2) Prod.snd
      (fun i => s i i.2.1.length) by
    have h2 : PT (fun p : Glued (List β) => (p.1.length - p.1.length, (body (p.1.drop p.1.length)).append p.2,
      (p.1.take p.1.length).reverse)) := h
    refine (h2.snd.snd.reverse.prodMk h2.snd.fst).congr fun p => ?_
    simp only [List.take_length, List.reverse_reverse, List.drop_length, body_nil,
      Word.nil_append]
  refine Calc.loop (s := s) (n := fun i => i.2.1.length) ?_ ?_ ?_
  · have h0 : PT (fun p : Glued (List β) => (decide (0 < p.1.length),
        (p.1.length, (body p.1).append p.2, ([] : List β)))) := by
      have h2 := h1.fst
      have h3 := h1.snd
      fun_prop
    exact h0
  · let J := {p : I × ℕ // p.2 < p.1.2.1.length}
    have hsize : PB (fun p : J => size p.1.1.2) (fun p => size (s p.1.1 p.1.2)) := by
      refine ((PB.const 10).mul PB.self).mono fun p => ?_
      have h1 := size_sublist (List.drop_sublist p.1.2 p.1.1.2.1)
      have h2 := size_sublist (List.take_sublist p.1.2 p.1.1.2.1)
      have h3 := size_list (p.1.1.2.1.drop p.1.2)
      have h4 := hlen p.1.1.2
      have h5 := size_nat_mono (Nat.sub_le p.1.1.2.1.length p.1.2)
      have h6 : size (p.1.1.2.1.take p.1.2).reverse = size (p.1.1.2.1.take p.1.2) := by
        rw [size_list, size_list, List.length_reverse]
        congr 2
        generalize p.1.1.2.1.take p.1.2 = l
        have key : ∀ u v : List β, (body (u ++ v)).len = (body u).len + (body v).len := by
          intro u v
          induction u with
          | nil => simp [body_nil]
          | cons x u ih => rw [List.cons_append, len_body_cons, len_body_cons, ih]; omega
        induction l with
        | nil => rfl
        | cons x l ih =>
          rw [List.reverse_cons, key, ih, len_body_cons, len_body_cons, body_nil]; simp; omega
      have h7 := size_nat p.1.1.2.1.length
      have h8 := size_list p.1.1.2.1
      simp only [s, size_pair, size_word, Word.len_append] at h1 h2 h3 h4 h5 h6 ⊢
      omega
    have hid := Calc.refl (orc := fun p : J => p.1.1.1) hsize
    have hcut : Calc (fun p : J => p.1.1.1) (fun p => size p.1.1.2) (fun p => s p.1.1 p.1.2)
        (fun p => (p.1.1.2.1[p.1.2]'p.2,
          (body (p.1.1.2.1.drop (p.1.2 + 1))).append p.1.1.2.2)) :=
      hid.snd.fst.out fun p => by
        simp only [s]
        rw [List.drop_eq_getElem_cons p.2, body_cons]
        exact List.append_assoc _ _ _
    have hc : PT (fun p : ℕ => (decide (1 < p), p - 1)) := by fun_prop
    have hc' := hc.calc hid.fst
    have hacc := (PT.cons (α := β × List β) (x := Prod.fst) (xs := Prod.snd) (by fun_prop)
      (by fun_prop)).calc (hcut.fst.pair hid.snd.snd)
    refine (hc'.fst.pair (hc'.snd.pair (hcut.snd.pair hacc))).congr fun p => ?_
    have h2 := p.2
    simp only [s, Prod.mk.injEq, true_and]
    refine ⟨decide_eq_decide.2 (by omega), by omega, ?_⟩
    rw [List.take_succ_eq_append_getElem p.2, List.reverse_append]; rfl
  · exact PB.self.mono fun i => by
      have h1 := length_le_size i.2.1
      have h2 := hlen i.2
      omega

end Splits

/-! Counting inputs with precision parameters. -/

theorem enc_detInput (w : Bits) (ε : ℚ) : enc ((show Word from w), ε) = detInput w ε := rfl

/-- The three parts of `randInput w ε δ`. -/
theorem Calc.randInput {u : I → α} {v : I → Word} {w : I → Bits} {ε δ : I → ℚ}
    (h : Calc orc sz u v) (e : ∀ i, v i = randInput (w i) (ε i) (δ i)) :
    Calc orc sz u (fun i => ((show Word from w i), ε i, δ i)) := by
  have h1 : Calc orc sz u (fun i => ((show Word from w i),
      (show Word from (Bit.rat (ε i) ++ Bit.rat (δ i))))) :=
    h.out fun i => by
      rw [e i]
      exact List.append_assoc _ _ _
  have h2 := Splits.rat.calc h1.snd (x := ε) (r := fun i => (Bit.rat (δ i) : Word))
    fun i => rfl
  exact h1.fst.pair (h2.fst.pair (h2.snd.out fun i => rfl))

/-! 3-CNF formulas. The words of the project omit the frames inside a clause. -/

/-- A clause with the encoding used by `Bit.formula`. -/
structure RawClause where
  clause : Clause
instance : Code RawClause :=
  ⟨fun c => literal c.1.1 ++ literal c.1.2.1 ++ literal c.1.2.2⟩

/-- A formula with the encoding `Bit.formula`. -/
structure RawFormula where
  formula : Formula
instance : Code RawFormula := ⟨fun φ => Bit.formula φ.formula⟩

theorem PT.clause : PT RawClause.clause := by
  have h0 : PT (fun c : RawClause => BitLib.word c) := PT.id.word
  have h1 := Splits.nat.pt h0.wtail (x := fun c => c.1.1.1)
    (r := fun c => (literal c.1.2.1 ++ literal c.1.2.2 : Bits)) fun c => List.append_assoc _ _ _
  have h2 := Splits.nat.pt h1.snd.wtail (x := fun c => c.1.2.1.1)
    (r := fun c => (literal c.1.2.2 : Bits)) fun c => rfl
  have h3 := Splits.nat.pt h2.snd.wtail (x := fun c => c.1.2.2.1) (r := fun c => Word.nil)
    fun c => (List.append_nil _).symm
  exact ((h1.fst.prodMk h0.whd).prodMk ((h2.fst.prodMk h1.snd.whd).prodMk
    (h3.fst.prodMk h2.snd.whd))).congr fun c => rfl

/-- Read a formula into the generic encoding of a list of triples of pairs. -/
theorem PT.formula : PT RawFormula.formula := by
  have h : PT (fun φ : RawFormula => φ.formula.map RawClause.mk) :=
    PT.of_enc PT.id fun φ => by
      change seq _ = seq _
      rw [List.map_map]; rfl
  refine (PT.map (f := fun (_ : RawFormula) (c : RawClause) => c.clause) h
    (PT.clause.comp (g := fun p : RawFormula × RawClause => p.2) (by fun_prop))).congr fun φ => ?_
  rw [List.map_map]; exact List.map_id _

/-! Vectors, configurations and graphs. -/

theorem enc_ofFn {n : ℕ} (f : Fin n → β) : enc (List.ofFn f) = vec fun i => enc (f i) := by
  rw [enc_list, vec, List.map_ofFn]; rfl

theorem enc_config {n : ℕ} {d : Fin n → ℕ} (x : Config d) :
    config x = enc (List.ofFn fun i => (x i).val) :=
  (enc_ofFn (fun i => (x i).val)).symm

/-- A graph with the encoding `Bit.graph`. -/
structure RawGraph where
  n : ℕ
  graph : Graph n
noncomputable instance : Code RawGraph := ⟨fun g => Bit.graph g.graph⟩

noncomputable section
open scoped Classical

/-- The adjacency matrix, row by row. -/
def adjacency {n : ℕ} (G : Graph n) : List (List Bool) :=
  List.ofFn fun i => List.ofFn fun j => decide (G.Adj i j)

theorem enc_adjacency {n : ℕ} (G : Graph n) : enc (adjacency G) =
    vec fun i => vec fun j => [decide (G.Adj i j)] := by
  rw [adjacency, enc_ofFn]
  simp only [enc_ofFn, enc_bool]

theorem PT.graph : PT (fun g : RawGraph => (g.n, adjacency g.graph)) := by
  have h := Splits.nat.pt (PT.id (α := RawGraph)) (x := fun g => g.n)
    (r := fun g => BitLib.word (adjacency g.graph)) fun g => by
      rw [enc_word', enc_adjacency]; rfl
  exact h.fst.prodMk (PT.of_enc h.snd fun g => rfl)

end
end Forest.BitLib
