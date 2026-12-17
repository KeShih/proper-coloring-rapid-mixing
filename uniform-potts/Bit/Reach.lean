import Bit.Piece
/-! Finite graph search. Each pass reads one previous set and builds a new one.
The procedure uses no enumeration of paths or vertex subsets. -/
open Finset Potts.Rotor
namespace Bit.Decision

variable {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V)

def grow (S : Finset V) :=
  U.filter (fun i => i ∈ S ∨ ∃ j ∈ S, G.Adj i j)

def ball (r : V) : ℕ → Finset V
  | 0 => if r ∈ U then {r} else ∅
  | n+1 => grow G U (ball r n)

def reach (r : V) := ball G U r U.card

variable {G U} {a b r i j c : V} {p : List V} {n : ℕ}

lemma ball_sub (r : V) (n : ℕ) : ball G U r n ⊆ U := by
  cases n with
  | zero => by_cases hr : r ∈ U <;> simp [ball,hr]
  | succ n => exact filter_subset _ _

lemma ball_grow (r : V) (n : ℕ) : ball G U r n ⊆ ball G U r (n+1) :=
  fun _ hi => mem_filter.mpr ⟨ball_sub r n hi,Or.inl hi⟩

lemma ball_mono (r : V) {n m : ℕ} (h : n ≤ m) : ball G U r n ⊆ ball G U r m :=
  monotone_nat_of_le_succ (f := ball G U r) (ball_grow r) h

lemma ball_walk (hi : i ∈ ball G U r n) :
    ∃ p, IsWalk G U p i r ∧ p.length ≤ n+1 := by
  induction n generalizing i with
  | zero =>
    by_cases hr : r ∈ U
    · simp [ball,hr] at hi
      subst i
      exact ⟨_,IsWalk.single hr,by simp⟩
    · simp [ball,hr] at hi
  | succ n ih =>
    obtain ⟨hu,hi|⟨j,hj,hij⟩⟩ := mem_filter.mp hi
    · obtain ⟨p,hp,he⟩ := ih hi
      exact ⟨_,hp,by omega⟩
    · obtain ⟨p,hp,he⟩ := ih hj
      exact ⟨_,hp.cons hij hu,by simpa only [List.length_cons] using Nat.succ_le_succ he⟩

lemma walk_ball (hp : IsWalk G U p i r) : i ∈ ball G U r (p.length-1) := by
  induction p generalizing i with
  | nil => exact False.elim (hp.ne_nil rfl)
  | cons a t ih =>
    have he : a = i := by simpa using hp.1
    subst a
    cases t with
    | nil =>
      have h : i = r := by simpa using hp.2.1
      subst i
      simpa [ball,hp.start_mem_set]
    | cons b t =>
      obtain ⟨hij,h'⟩ := List.isChain_cons_cons.mp hp.2.2.1
      have hb : IsWalk G U (b::t) b r := ⟨rfl,by simpa only [List.getLast?_cons_cons] using
        hp.2.1,h',fun _ h => hp.2.2.2 _ (List.mem_cons_of_mem _ h)⟩
      have hi := ih hb
      simp only [List.length_cons,Nat.add_sub_cancel] at hi ⊢
      exact mem_filter.mpr ⟨hp.start_mem_set,Or.inr ⟨b,hi,hij⟩⟩

lemma mem_reach : i ∈ reach G U r ↔ ∃ p, IsWalk G U p r i := by
  constructor
  · intro hi
    obtain ⟨p,hp,_⟩ := ball_walk (n := U.card) hi
    exact ⟨_,hp.reverse⟩
  · rintro ⟨p,hp⟩
    obtain ⟨q,hq,_,hl⟩ := exists_path hp.reverse
    exact ball_mono r (Nat.sub_le _ _ |>.trans hl) (walk_ball hq)

lemma reach_sub (r : V) : reach G U r ⊆ U := ball_sub r _

lemma reach_self (hr : r ∈ U) : r ∈ reach G U r :=
  mem_reach.mpr ⟨_,IsWalk.single hr⟩

lemma reach_eq_comp (G : SimpleGraph V) [DecidableRel G.Adj] (r : V) :
    reach G univ r = comp G r := by
  ext i
  rw [mem_reach]
  constructor
  · rintro ⟨p,hp⟩
    suffices aux : ∀ (p : List V) (a : V), IsWalk G univ p a i → a ∈ comp G r → i ∈ comp G r from
      aux p r hp (self_mem_comp r)
    intro p
    induction p with
    | nil => exact fun a h _ => False.elim (h.ne_nil rfl)
    | cons a t ih =>
      intro j h hj
      have he : a = j := by simpa using h.1
      subst a
      cases t with
      | nil =>
        have h' : j = i := by simpa using h.2.1
        rwa [← h']
      | cons b t =>
        obtain ⟨h1,h2⟩ := List.isChain_cons_cons.mp h.2.2.1
        exact ih b ⟨rfl,by simpa only [List.getLast?_cons_cons] using h.2.1,
          h2, fun _ _ => mem_univ _⟩ (comp_closed hj h1)
  · intro hi
    obtain ⟨p,hp⟩ := connIn_comp r r (self_mem_comp r) i hi
    exact ⟨_,hp.mono (subset_univ _)⟩

end Bit.Decision
