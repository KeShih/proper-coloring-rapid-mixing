import Bit.Choices

/-! Both recursive branches are executed. A cost recurrence is proved
against the call count of the certified decision procedure. -/
open Finset Potts.Rotor
namespace Bit.Work
open Decision

@[simp] lemma ticks_next {α β : Type*} (x : Job α) (f : α → Job β) :
    (x.next f).ticks = x.ticks + (f x.out).ticks := rfl
@[simp] lemma ticks_pad {α : Type*} (x : Job α) (n : ℕ) :
    (x.pad n).ticks = x.ticks + n := rfl
@[simp] lemma ticks_step {α : Type*} (x : α) (n : ℕ) :
    (step x n).ticks = n := rfl

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (vs : List V)

def solveJob : ℕ → Finset V → (V → Finset ℕ) → V → Job Bool
  | 0,_,_,_ => step false 1
  | f+1,U,L,r =>
    (cutJob G U vs).next fun pick =>
      match pick with
      | none => (paintJob G U L vs r).next (fun x => blockJob G U L x r)
      | some (c,a) =>
        (paintJob G U L vs c).next fun x =>
        (sidesJob G U c a).next fun pq =>
        (fillJob G U L x c).next fun fill =>
        (pieceJob G U pq.1 L x c).next fun l =>
        (pieceJob G U pq.2 L x c).next fun l' =>
        (solveJob f pq.1 l c).next fun u =>
        (solveJob f pq.2 l' c).next fun v =>
        step (fill || (u || v)) 2

def nodeCost (N : ℕ) :=
  cutCost N + paintCost N + blockCost N + sidesCost N +
    (availableCost N+1) + pieceCost N + pieceCost N + 3

lemma solve_out (f : ℕ) (U : Finset V) (L : V → Finset ℕ) (r : V) :
    (solveJob G vs f U L r).out = (solve G vs f U L r).1 := by
  induction f generalizing U L r with
  | zero => rfl
  | succ f ih =>
    rw [solveJob,solve,out_next,cut_out]
    cases cut G U vs with
    | none => simp only [out_next,paint_out,block_out]
    | some p =>
      obtain ⟨c,a⟩ := p
      simp only [out_next,paint_out,fill_out,sides_out,piece_out,out_step,ih]

variable {N : ℕ}
theorem solve_ticks (hn : Fintype.card V ≤ N) (hv : vs.length ≤ N) (f : ℕ)
    (U : Finset V) (L : V → Finset ℕ) (r : V) (hl : ∀ v, (L v).card ≤ N) :
    (solveJob G vs f U L r).ticks ≤ (solve G vs f U L r).2 * nodeCost N := by
  induction f generalizing U L r with
  | zero =>
    simp only [solveJob,solve,one_mul,ticks_step,nodeCost]
    omega
  | succ f ih =>
    have ct := cut_ticks G U hn hv
    have pt := paint_ticks G U L hn hl hv
    rw [solveJob,solve,ticks_next,cut_out]
    cases cut G U vs with
    | none =>
      simp only [ticks_next,paint_out,one_mul,nodeCost]
      have pb := block_ticks G U L (paint G U L vs r) r hn hl
      have pp := pt r
      omega
    | some p =>
      obtain ⟨c,a⟩ := p
      let x := paint G U L vs c
      let P := firstSide G U c a
      let Q := secondSide G U c a
      have st := sides_ticks G U c hn a
      have ft : (fillJob G U L x c).ticks ≤ availableCost N+1 :=
        Nat.succ_le_succ (available_ticks G U L hn hl x c)
      have pt' := pt c
      have p1 := piece_ticks G U P L x c hn hl
      have p2 := piece_ticks G U Q L x c hn hl
      have h1 := ih P _ c (piece_cards G U P L x c hl)
      have h2 := ih Q _ c (piece_cards G U Q L x c hl)
      simp only [ticks_next,ticks_step,paint_out,sides_out,piece_out,add_mul,one_mul]
      have cost : (cutJob G U vs).ticks + (paintJob G U L vs c).ticks +
          (sidesJob G U c a).ticks + (fillJob G U L x c).ticks +
          (pieceJob G U P L x c).ticks + (pieceJob G U Q L x c).ticks + 2 ≤ nodeCost N := by
        unfold nodeCost
        omega
      simp only [P,Q,x] at cost h1 h2
      omega

def queryJob (L : V → Finset ℕ) :=
  allIn univ (fun r => (ballJob G univ r (Fintype.card V)).next
    (fun U => solveJob G vs vs.length U L r))

def queryCost (N : ℕ) := N*(ballCost N + (2*N+1)*nodeCost N + 1)

theorem query_out (L : V → Finset ℕ) (hv : ∀ v, v ∈ vs) :
    (queryJob G vs L).out = test G vs L := by
  apply Bool.eq_iff_iff.mpr
  simp only [queryJob,out_all,out_next,ball_out,solve_out,test,List.all_eq_true,reach,
    card_univ,mem_univ,true_implies,hv]

theorem query_ticks (L : V → Finset ℕ) (hv : ∀ v, v ∈ vs) (hnd : vs.Nodup)
    (hn : Fintype.card V ≤ N) (hl : ∀ v, (L v).card ≤ N)
    (hd : ∀ v, G.degree v ≤ (L v).card) :
    (queryJob G vs L).ticks ≤ queryCost N := by
  have he : vs.length = Fintype.card V := by
    rw [← List.toFinset_card_of_nodup hnd,show vs.toFinset = univ by ext; simp [hv],card_univ]
  apply all_bound (card_univ.le.trans hn)
  intro r _
  apply next_bound (ball_ticks G univ hn r hn)
  have hrc : (ballJob G univ r (Fintype.card V)).out = comp G r := by
    rw [ball_out,← reach_eq_comp,reach,card_univ]
  simp only [hrc]
  refine (solve_ticks G vs hn (he.le.trans hn) _ _ _ _ hl).trans (Nat.mul_le_mul_right _ ?_)
  have hc : (comp G r).card ≤ vs.length := (card_le_univ _).trans he.ge
  exact (solve_spec hv hnd (connIn_comp (G := G) r) (self_mem_comp r)
    (degList_comp (degList_of_degree hd) r) hc).2.trans (by omega)

end Bit.Work
