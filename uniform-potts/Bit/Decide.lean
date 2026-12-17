import Bit.Cuts
import Bit.Paint

/-! An exact decision procedure with explicit counts of recursive calls. -/
open Finset Potts.Rotor
namespace Bit.Decision
variable {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (vs : List V)

def canFill (U : Finset V) (L : V → Finset ℕ) (x : V → Option ℕ) (r : V) : Bool :=
  decide (∃ k ∈ L r, ∀ j ∈ nbr G U r, x j ≠ some k)

def solve : ℕ → Finset V → (V → Finset ℕ) → V → Bool × ℕ
  | 0, _, _, _ => (false,1)
  | f+1, U, L, r =>
    match cut G U vs with
    | none => (decide (Accept G U L (paint G U L vs r) r),1)
    | some (c,a) =>
      let x := paint G U L vs c
      let P := firstSide G U c a
      let Q := secondSide G U c a
      let u := solve f P (pieceList G U P L x c) c
      let v := solve f Q (pieceList G U Q L x c) c
      (canFill G U L x c || (u.1 || v.1),1 + u.2 + v.2)

def test (L : V → Finset ℕ) : Bool :=
  vs.all (fun r => (solve G vs vs.length (reach G univ r) L r).1)

def calls (L : V → Finset ℕ) : ℕ :=
  (vs.map (fun r => (solve G vs vs.length (reach G univ r) L r).2)).sum

variable {G vs} {U : Finset V} {L : V → Finset ℕ} {r : V} {f : ℕ}

theorem solve_spec (hv : ∀ v, v ∈ vs) (hn : vs.Nodup)
    (hc : ConnIn G U) (hr : r ∈ U) (hd : DegList G U L) (hf : U.card ≤ f) :
    ((solve G vs f U L r).1 = true ↔ Colorable G U L) ∧
      (solve G vs f U L r).2 ≤ max 1 (2 * U.card - 3) := by
  induction f generalizing U L r with
  | zero => have := card_pos.mpr ⟨_,hr⟩; omega
  | succ f ih =>
    rw [solve]
    cases he : cut G U vs with
    | none =>
      simp only [decide_eq_true_eq]
      exact ⟨block hc (noCut hv he) hd (painted hv hn hc hr hd), le_max_left _ _⟩
    | some p =>
      obtain ⟨c,a⟩ := p
      obtain ⟨s,hec,h1,h2⟩ := sides hc he
      let x := paint G U L vs s.c
      have hm := s.hcard
      have hg := s.hge1
      have hg' := s.hge2
      have hx : Hole G U L x s.c := painted hv hn hc (s.hsub1 s.hc1) hd
      obtain ⟨hu,hu'⟩ := ih s.hconn1 s.hc1 (degList_piece s.hsub1 s.hsep1 hd x) (by omega)
      obtain ⟨hw,hw'⟩ := ih s.hconn2 s.hc2 (degList_piece s.hsub2 s.hsep2 hd x) (by omega)
      simp only [← h1, ← h2, Bool.or_eq_true, canFill, decide_eq_true_eq]
      have hsplit := split_correct s hd hx
      unfold x at hu hw hu' hw' hsplit
      simp only [hec] at hu hw hu' hw' hsplit
      constructor
      · rw [hsplit]
        exact or_congr Iff.rfl (or_congr hu hw)
      · omega

theorem test_iff (hv : ∀ v, v ∈ vs) (hn : vs.Nodup)
    (hd : ∀ v, G.degree v ≤ (L v).card) :
    test G vs L = rotorTest G L ∧ calls G vs L ≤ vs.length * (2*vs.length+1) := by
  have hsize : vs.length = Fintype.card V := by
    rw [← List.toFinset_card_of_nodup hn,show vs.toFinset = univ by ext; simp [hv],card_univ]
  have hspec (r : V) := solve_spec hv hn (connIn_comp (G := G) r) (self_mem_comp r)
    (degList_comp (degList_of_degree hd) r) ((card_le_univ _).trans hsize.ge)
  constructor
  · apply Bool.eq_iff_iff.mpr
    simp only [test,List.all_eq_true,reach_eq_comp,rotorTest_iff hd]
    exact ⟨fun h => colorable_of_comps fun r => (hspec r).1.mp (h r (hv r)),
      fun h r _ => (hspec r).1.mpr (colorable_mono h (subset_univ _))⟩
  · let g := fun r => (solve G vs vs.length (reach G univ r) L r).2
    have hb (r : V) : g r ≤ 2*vs.length+1 := by
      simp only [g,reach_eq_comp]
      have := card_le_univ (comp G r)
      exact (hspec r).2.trans (by omega)
    suffices aux : ∀ t : List V, (t.map g).sum ≤ t.length * (2*vs.length+1) from aux vs
    intro t
    induction t with
    | nil => simp
    | cons r t ih =>
      simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.add_mul,one_mul]
      have := hb r
      omega

end Bit.Decision
#print axioms Bit.Decision.test_iff
