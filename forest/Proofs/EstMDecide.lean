import Proofs.EstMGraph
import Proofs.EstGreedy

/-!
# Est: deciding the failed hard components on the parsed data

The decision `failed_iff_greedy` (Corollary `count:family`) as functions of the parsed data
`d : CData`, identified with the specification on `cdata s` and polynomial time on every `d`.

* `cRrefReduce`, `cRrefInsert`, `cRrefOf`: echelon bases on lists, `cRrefOf_spec` (equal to
  `rrefOf` on `List.ofFn`); one insertion is polynomial time on all inputs (`cRrefInsert_pt`).
* `cEvalX`, `cEvalX_spec`; `cEvalX_pt` when the exponents are bounded by a computed unary word.
* `cGreedyBlank`, `cGreedyBlank_spec`, `cGreedyBlank_pt`.
* `cLayerBasis`, `cLayerBasis_spec`: the layered bases with the tokens `2^a` of `layerBasis`.
* `cFailedComp`, `cFailedComp_spec`, `cFailed`, `mem_cFailed`, `cFailedComp_pt`, `cFailed_pt`.

Two points differ from a literal transcription of `layerBasis`.

1. **Compressed colors.** Colors are binary numbers, so the tokens `2^a` themselves (and the
   entries of `layerBasis … s.g.L …`) can be exponentially long; `cLayerBasis` is therefore not
   polynomial time.  The machine renames each color `c` to its first position `md_phi d c` in the
   flattened lists (injective on the occurring colors, at most their total length) and runs the
   criterion for the renamed lists `md_LZ s` (`md_failed_iff`: renaming does not change list
   colorability, and the renamed greedy coloring is still a one-blank coloring).
2. **Guarded insertions.** The machine computes all layers at once (one basis per vertex of
   the component, `|C| - 1` rounds) and skips an insertion whose result is larger than a
   polynomial bound `md_Sd d`; so it is polynomial time on every input.  On the parsed data
   no insertion is skipped (`md_guard`): every intermediate basis is the echelon basis of a
   prefix of the generators, whose entries are bounded by `layerBasis_entry_bound`, and clearing
   denominators (`md_clear`) and the Cramer bound `rref_entry_bound` bound its entries.
-/

set_option autoImplicit false
noncomputable section
open scoped Classical
namespace Forest.Est
open Forest Forest.Estimator Forest.BitLib

/-! ## Echelon bases on lists -/

/-- A pivot row as a pair of natural numbers and a list of rationals. -/
def md_cv {m : ℕ} (pb : Fin m × (Fin m → ℚ)) : ℕ × List ℚ := (pb.1.val, List.ofFn pb.2)

/-- `c - ∑_{(p, x) ∈ B} c[p] • x`, coordinatewise. -/
def cRrefReduce (B : List (ℕ × List ℚ)) (c : List ℚ) : List ℚ :=
  (List.range c.length).map fun i =>
    c.getD i 0 - (B.map fun x => c.getD x.1 0 * x.2.getD i 0).sum

/-- The index of the first nonzero entry. -/
def md_piv (d : List ℚ) : ℕ := (d.takeWhile fun t => decide (t = 0)).length

/-- The order of pivot rows. -/
def md_r (x y : ℕ × List ℚ) : Prop := x.1 < y.1

instance md_decRel : DecidableRel md_r := fun x y => Nat.decLt x.1 y.1

/-- The new basis after adding the reduced vector `d` with pivot `p`. -/
def md_new (B : List (ℕ × List ℚ)) (d : List ℚ) (p : ℕ) : List (ℕ × List ℚ) :=
  (B.map fun x => (x.1, List.zipWith (fun a b => a - x.2.getD p 0 * b) x.2
      (d.map fun t => (d.getD p 0)⁻¹ * t))).orderedInsert md_r
    (p, d.map fun t => (d.getD p 0)⁻¹ * t)

/-- Insert one vector into an echelon basis (no change if it lies in the span). -/
def cRrefInsert (B : List (ℕ × List ℚ)) (c : List ℚ) : List (ℕ × List ℚ) :=
  if (cRrefReduce B c).all (fun t => decide (t = 0)) then B
  else md_new B (cRrefReduce B c) (md_piv (cRrefReduce B c))

/-- The echelon basis of a list of vectors. -/
def cRrefOf (G : List (List ℚ)) : List (ℕ × List ℚ) := G.foldl cRrefInsert []

theorem md_getD_ofFn {m : ℕ} (f : Fin m → ℚ) (i : Fin m) : (List.ofFn f).getD i.val 0 = f i := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn]
  simp

theorem md_list_sum_apply {m : ℕ} {β : Type*} (L : List β) (g : β → Fin m → ℚ) (i : Fin m) :
    (L.map g).sum i = (L.map fun x => g x i).sum := by
  induction L with
  | nil => rfl
  | cons a t ih => simp [ih]

theorem md_reduce_spec {m : ℕ} (B : List (Fin m × (Fin m → ℚ))) (c : Fin m → ℚ) :
    cRrefReduce (B.map md_cv) (List.ofFn c) = List.ofFn (rrefReduce B c) := by
  apply List.ext_getElem
  · simp [cRrefReduce]
  · intro i h1 h2
    have hi : i < m := by simpa using h2
    simp only [cRrefReduce, List.getElem_map, List.getElem_range, List.getElem_ofFn]
    unfold rrefReduce
    rw [Pi.sub_apply, md_list_sum_apply, List.map_map]
    rw [md_getD_ofFn c ⟨i, hi⟩]
    congr 1
    congr 1
    refine List.map_congr_left fun x _ => ?_
    simp only [Function.comp_apply, md_cv, Pi.smul_apply, smul_eq_mul]
    rw [md_getD_ofFn c x.1, md_getD_ofFn x.2 ⟨i, hi⟩]

theorem md_takeWhile_length (l : List ℚ) (k : ℕ) (hk : k < l.length) (hne : l[k] ≠ 0)
    (hz : ∀ j (hj : j < k), l[j]'(by omega) = 0) :
    (l.takeWhile fun t => decide (t = 0)).length = k := by
  induction l generalizing k with
  | nil => simp at hk
  | cons a t ih =>
    cases k with
    | zero =>
      simp only [List.getElem_cons_zero] at hne
      simp [hne]
    | succ k =>
      have ha : a = 0 := hz 0 (by omega)
      rw [List.takeWhile_cons, if_pos (by simpa using ha), List.length_cons]
      congr 1
      exact ih k (by simpa using hk) (by simpa using hne)
        (fun j hj => by simpa using hz (j + 1) (by omega))

theorem md_piv_spec {m : ℕ} (d : Fin m → ℚ) (h : d ≠ 0) :
    md_piv (List.ofFn d) = (rr_piv d h).val := by
  obtain ⟨h1, h2⟩ := rr_piv_spec h
  unfold md_piv
  refine md_takeWhile_length _ _ (by simp) (by simpa using h1) fun j hj => ?_
  simp only [List.getElem_ofFn]
  exact h2 ⟨j, by omega⟩ hj

theorem md_ins_spec {m : ℕ} (x : Fin m × (Fin m → ℚ)) :
    ∀ L : List (Fin m × (Fin m → ℚ)),
      (rr_ins x L).map md_cv = (L.map md_cv).orderedInsert md_r (md_cv x)
  | [] => by simp [rr_ins]
  | y :: ys => by
    rw [rr_ins, List.map_cons, List.orderedInsert_cons]
    have e : md_r (md_cv x) (md_cv y) ↔ x.1 < y.1 := by
      simp only [md_r, md_cv]; exact Iff.rfl
    by_cases hxy : x.1 < y.1
    · rw [if_pos hxy, if_pos (e.mpr hxy)]
      simp
    · rw [if_neg hxy, if_neg (fun h => hxy (e.mp h)), List.map_cons, md_ins_spec x ys]

theorem md_new_spec {m : ℕ} (B : List (Fin m × (Fin m → ℚ))) (d : Fin m → ℚ) (p : Fin m) :
    (rr_new B d p).map md_cv = md_new (B.map md_cv) (List.ofFn d) p.val := by
  have he : List.ofFn ((d p)⁻¹ • d) =
      (List.ofFn d).map fun t => ((List.ofFn d).getD p.val 0)⁻¹ * t := by
    rw [md_getD_ofFn, List.map_ofFn]
    rfl
  rw [rr_new, md_ins_spec, md_new, List.map_map, List.map_map]
  simp only [md_cv]
  rw [he]
  congr 1
  refine List.map_congr_left fun x _ => ?_
  simp only [Function.comp_apply, md_cv]
  congr 1
  rw [md_getD_ofFn]
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp

theorem md_all_zero {m : ℕ} (f : Fin m → ℚ) :
    (List.ofFn f).all (fun t => decide (t = 0)) = true ↔ f = 0 := by
  rw [List.all_eq_true]
  constructor
  · intro h
    funext i
    have := h (f i) (List.mem_ofFn.mpr ⟨i, rfl⟩)
    simpa using this
  · intro h t ht
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ht
    simp [h]

theorem md_insert_spec {m : ℕ} (B : List (Fin m × (Fin m → ℚ))) (c : Fin m → ℚ) :
    cRrefInsert (B.map md_cv) (List.ofFn c) = (rrefInsert B c).map md_cv := by
  unfold cRrefInsert rrefInsert
  rw [md_reduce_spec]
  by_cases h : rrefReduce B c = 0
  · rw [dif_pos h, if_pos ((md_all_zero _).mpr h)]
  · rw [dif_neg h, if_neg (fun h' => h ((md_all_zero _).mp h')), md_new_spec,
      md_piv_spec _ h]

theorem md_foldl_spec {m : ℕ} (G : List (Fin m → ℚ)) :
    ∀ B : List (Fin m × (Fin m → ℚ)),
      (G.map List.ofFn).foldl cRrefInsert (B.map md_cv) = (G.foldl rrefInsert B).map md_cv := by
  induction G with
  | nil => intro B; rfl
  | cons c G ih =>
    intro B
    rw [List.map_cons, List.foldl_cons, List.foldl_cons, md_insert_spec, ih]

theorem cRrefOf_spec {m : ℕ} (G : List (Fin m → ℚ)) :
    cRrefOf (G.map List.ofFn) = (rrefOf G).map (fun pb => (pb.1.val, List.ofFn pb.2)) := by
  have h := md_foldl_spec G []
  exact h

/-! ### Polynomial time of one insertion -/

section RrefPT
variable {α : Type*} [Code α]

@[fun_prop] theorem md_reduce_comp {B : α → List (ℕ × List ℚ)} {c : α → List ℚ} (hB : PT B)
    (hc : PT c) : PT (fun a => cRrefReduce (B a) (c a)) := by
  have q1 : PT (fun q : α × ℕ => q.1) := PT.fst PT.id
  have q2 : PT (fun q : α × ℕ => q.2) := PT.snd PT.id
  have r11 : PT (fun r : (α × ℕ) × (ℕ × List ℚ) => r.1.1) := PT.fst (PT.fst PT.id)
  have r12 : PT (fun r : (α × ℕ) × (ℕ × List ℚ) => r.1.2) := PT.snd (PT.fst PT.id)
  have r21 : PT (fun r : (α × ℕ) × (ℕ × List ℚ) => r.2.1) := PT.fst (PT.snd PT.id)
  have r22 : PT (fun r : (α × ℕ) × (ℕ × List ℚ) => r.2.2) := PT.snd (PT.snd PT.id)
  have hx : PT (fun r : (α × ℕ) × (ℕ × List ℚ) =>
      (c r.1.1).getD r.2.1 0 * r.2.2.getD r.1.2 0) :=
    PT.rat_mul (PT.listGetD (hc.comp r11) r21 (PT.const 0)) (PT.listGetD r22 r12 (PT.const 0))
  have hs := PT.map (xs := fun q : α × ℕ => B q.1)
    (f := fun (q : α × ℕ) (x : ℕ × List ℚ) => (c q.1).getD x.1 0 * x.2.getD q.2 0)
    (hB.comp q1) hx
  have hi : PT (fun q : α × ℕ => (c q.1).getD q.2 0 -
      ((B q.1).map fun (x : ℕ × List ℚ) => (c q.1).getD x.1 0 * x.2.getD q.2 0).sum) :=
    PT.rat_sub (PT.listGetD (hc.comp q1) q2 (PT.const 0)) (PT.ratSum hs)
  have hm := PT.map (xs := fun a : α => List.range (c a).length)
    (f := fun (a : α) (i : ℕ) => (c a).getD i 0 -
      ((B a).map fun (x : ℕ × List ℚ) => (c a).getD x.1 0 * x.2.getD i 0).sum)
    (PT.range_length hc) hi
  exact hm

@[fun_prop] theorem md_piv_comp {d : α → List ℚ} (hd : PT d) : PT (fun a => md_piv (d a)) := by
  have hp : PT (fun q : α × ℚ => decide (q.2 = 0)) := PT.rat_dec_eq (PT.snd PT.id) (PT.const 0)
  have h := PT.takeWhile (xs := d) (p := fun (_ : α) (t : ℚ) => decide (t = 0)) hd hp
  exact PT.length h

@[fun_prop] theorem md_new_comp {B : α → List (ℕ × List ℚ)} {d : α → List ℚ} {p : α → ℕ}
    (hB : PT B) (hd : PT d) (hp : PT p) : PT (fun a => md_new (B a) (d a) (p a)) := by
  have q1 : PT (fun q : α × ℚ => q.1) := PT.fst PT.id
  have q2 : PT (fun q : α × ℚ => q.2) := PT.snd PT.id
  have he0 : PT (fun q : α × ℚ => ((d q.1).getD (p q.1) 0)⁻¹ * q.2) :=
    PT.rat_mul (PT.rat_inv (PT.listGetD (hd.comp q1) (hp.comp q1) (PT.const 0))) q2
  have he := PT.map (xs := d) (f := fun (a : α) (t : ℚ) => ((d a).getD (p a) 0)⁻¹ * t) hd he0
  have r1 : PT (fun r : α × (ℕ × List ℚ) => r.1) := PT.fst PT.id
  have r21 : PT (fun r : α × (ℕ × List ℚ) => r.2.1) := PT.fst (PT.snd PT.id)
  have r22 : PT (fun r : α × (ℕ × List ℚ) => r.2.2) := PT.snd (PT.snd PT.id)
  have hz : PT (fun t : (α × (ℕ × List ℚ)) × ℚ × ℚ =>
      t.2.1 - t.1.2.2.getD (p t.1.1) 0 * t.2.2) :=
    PT.rat_sub (PT.fst (PT.snd PT.id))
      (PT.rat_mul (PT.listGetD (PT.snd (PT.snd (PT.fst PT.id)))
        (hp.comp (PT.fst (PT.fst PT.id))) (PT.const 0)) (PT.snd (PT.snd PT.id)))
  have hzw := PT.zipWith (xs := fun r : α × (ℕ × List ℚ) => r.2.2)
    (ys := fun r : α × (ℕ × List ℚ) => (d r.1).map fun t => ((d r.1).getD (p r.1) 0)⁻¹ * t)
    (f := fun (r : α × (ℕ × List ℚ)) (u v : ℚ) => u - r.2.2.getD (p r.1) 0 * v)
    r22 (he.comp r1) hz
  have hrow := PT.map (xs := B)
    (f := fun (a : α) (x : ℕ × List ℚ) => (x.1, List.zipWith (fun u v => u - x.2.getD (p a) 0 * v)
      x.2 ((d a).map fun t => ((d a).getD (p a) 0)⁻¹ * t))) hB (PT.prodMk r21 hzw)
  have hr : PT (fun q : (ℕ × List ℚ) × (ℕ × List ℚ) => decide (md_r q.1 q.2)) :=
    (PT.dec_lt (PT.fst (PT.fst PT.id)) (PT.fst (PT.snd PT.id))).congr fun _ =>
      decide_eq_decide.2 Iff.rfl
  have hins := (PT.orderedInsert md_r hr).comp (PT.prodMk hrow (PT.prodMk hp he))
  exact hins

@[fun_prop] theorem md_cRrefInsert_comp {B : α → List (ℕ × List ℚ)} {c : α → List ℚ}
    (hB : PT B) (hc : PT c) : PT (fun a => cRrefInsert (B a) (c a)) := by
  have hd := md_reduce_comp hB hc
  have hall := PT.all (xs := fun a => cRrefReduce (B a) (c a))
    (p := fun (_ : α) (t : ℚ) => decide (t = 0)) hd (PT.rat_dec_eq (PT.snd PT.id) (PT.const 0))
  have h := PT.ite (p := fun a => (cRrefReduce (B a) (c a)).all (fun t => decide (t = 0)) = true)
    (PT.dec_true hall) hB (md_new_comp hB hd (md_piv_comp hd))
  exact h

/-- **One insertion is polynomial time** (on all inputs). -/
theorem cRrefInsert_pt : PT (fun p : List (ℕ × List ℚ) × List ℚ => cRrefInsert p.1 p.2) :=
  md_cRrefInsert_comp (PT.fst PT.id) (PT.snd PT.id)

end RrefPT

/-! ## Evaluation of a flattened row at the tokens `2^{X_i}` -/

/-- `∑_{i < |X|} p_i · 2^{X_i} + p_{|X|}`. -/
def cEvalX (X : List ℕ) (p : List ℚ) : ℚ :=
  ((List.range X.length).map fun i => p.getD i 0 * 2 ^ X.getD i 0).sum + p.getD X.length 0

theorem md_range_map_sum (g : ℕ → ℚ) : ∀ n : ℕ, ((List.range n).map g).sum = ∑ i : Fin n, g i.val
  | 0 => by simp
  | n + 1 => by
    rw [List.range_succ, List.map_append, List.sum_append, md_range_map_sum g n,
      Fin.sum_univ_castSucc]
    simp

theorem md_getD_ofFn' {β : Type*} {m : ℕ} (f : Fin m → β) (d : β) {k : ℕ} (hk : k < m) :
    (List.ofFn f).getD k d = f ⟨k, hk⟩ := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn]
  simp [hk]

theorem cEvalX_spec {n : ℕ} (X : Fin n → ℕ) (f : Fin (n + 1) → ℚ) :
    cEvalX (List.ofFn X) (List.ofFn f) = evalX X (flatRow.symm f) := by
  rw [evalX_apply, da_flatRow_symm_apply, cEvalX, md_range_map_sum, List.length_ofFn]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [md_getD_ofFn' f 0 (by omega), md_getD_ofFn' X 0 i.2]
    rfl
  · rw [md_getD_ofFn' f 0 (by omega)]
    rfl

/-- The evaluation is polynomial time when the exponents are bounded by the length of a word
that is computed in polynomial time (for example, compressed colors). -/
theorem cEvalX_pt {α : Type*} [Code α] {X : α → List ℕ} {p : α → List ℚ} {w : α → Word}
    (hX : PT X) (hp : PT p) (hw : PT w) (hb : ∀ a, ∀ x ∈ X a, x ≤ (w a).len) :
    PT (fun a => cEvalX (X a) (p a)) := by
  have q1 : PT (fun q : α × ℕ => q.1) := PT.fst PT.id
  have q2 : PT (fun q : α × ℕ => q.2) := PT.snd PT.id
  have hpow : PT (fun q : α × ℕ => (2 : ℚ) ^ (X q.1).getD q.2 0) := by
    refine PT.rat_pow (x := fun _ => (2 : ℚ)) (n := fun q : α × ℕ => (X q.1).getD q.2 0)
      (w := fun q : α × ℕ => w q.1) (PT.const 2) (PT.listGetD (hX.comp q1) q2 (PT.const 0))
      (hw.comp q1) fun q => ?_
    rw [List.getD_eq_getElem?_getD]
    cases h : (X q.1)[q.2]? with
    | none => exact Nat.zero_le _
    | some x => exact hb q.1 x (List.mem_of_getElem? h)
  have hterm : PT (fun q : α × ℕ => (p q.1).getD q.2 0 * 2 ^ (X q.1).getD q.2 0) :=
    PT.rat_mul (PT.listGetD (hp.comp q1) q2 (PT.const 0)) hpow
  have hm := PT.map (xs := fun a => List.range (X a).length)
    (f := fun (a : α) (i : ℕ) => (p a).getD i 0 * 2 ^ (X a).getD i 0) (PT.range_length hX) hterm
  have h := PT.rat_add (PT.ratSum hm) (PT.listGetD hp (PT.length hX) (PT.const 0))
  exact h

/-! ## The greedy one-blank coloring -/

/-- The least color of the list of `v` not used by a colored hard neighbour (`0` if none);
the state holds `some c` at the colored sites and `none` elsewhere. -/
def md_pick (d : CData) (st : List (Option ℕ)) (v : ℕ) : ℕ :=
  (((cLists d).getD v []).find? fun c =>
    (cHardNbr d v).all fun j => !decide (st.getD j none = some c)).getD 0

/-- Color `v`. -/
def md_gstep (d : CData) (st : List (Option ℕ)) (v : ℕ) : List (Option ℕ) :=
  st.set v (some (md_pick d st v))

/-- Nothing colored. -/
def md_ginit (d : CData) : List (Option ℕ) := (mg_V d).map fun _ => none

/-- The greedy coloring along the order of Lemma 11.2 without its last vertex `r`; other
sites get `0`. -/
def cGreedyBlank (d : CData) (r : ℕ) : List ℕ :=
  ((cHardOrder d r).dropLast.foldl (md_gstep d) (md_ginit d)).map fun o => o.getD 0

/-- The list form of a state of the fold defining `greedyBlank`. -/
def md_rep {n : ℕ} (p : (Fin n → ℕ) × Finset (Fin n)) : List (Option ℕ) :=
  List.ofFn fun i => if i ∈ p.2 then some (p.1 i) else none

theorem md_find_sort (S : Finset ℕ) (q : ℕ → Bool) (P : ℕ → Prop) {inst : DecidablePred P}
    (hq : ∀ c ∈ S, q c = true ↔ P c) :
    ((S.sort (· ≤ ·)).find? q).getD 0 =
      if h : (S.filter P).Nonempty then (S.filter P).min' h else 0 := by
  have hf : (S.sort (· ≤ ·)).filter q = (S.filter P).sort (· ≤ ·) := by
    refine List.Pairwise.eq_of_mem_iff
      ((List.sortedLT_iff_pairwise.mp (Finset.sortedLT_sort S)).filter q)
      (List.sortedLT_iff_pairwise.mp (Finset.sortedLT_sort _)) fun c => ?_
    · rw [List.mem_filter, Finset.mem_sort, Finset.mem_sort, Finset.mem_filter]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨h1, (hq c h1).mp h2⟩
      · rintro ⟨h1, h2⟩; exact ⟨h1, (hq c h1).mpr h2⟩
  rw [← List.head?_filter, hf]
  split_ifs with h
  · have hl : 0 < ((S.filter P).sort (· ≤ ·)).length := by
      rw [Finset.length_sort]; exact h.card_pos
    rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hl, Option.getD_some,
      Finset.min'_eq_sorted_zero]
  · rw [Finset.not_nonempty_iff_eq_empty.mp h, Finset.sort_empty]
    rfl

theorem md_lists_cdata (s : Estimator.Setup) (v : Fin s.g.n) :
    (cLists (cdata s)).getD v.val [] = (s.g.L v).sort (· ≤ ·) := by
  rw [cLists_cdata, List.getD_eq_getElem?_getD, getElem?_parsedLists]
  rfl

theorem md_rep_getD {n : ℕ} (p : (Fin n → ℕ) × Finset (Fin n)) (j : Fin n) :
    (md_rep p).getD j.val none = if j ∈ p.2 then some (p.1 j) else none :=
  md_getD_ofFn' _ _ j.2

theorem md_pick_spec (s : Estimator.Setup) (p : (Fin s.g.n → ℕ) × Finset (Fin s.g.n))
    (v : Fin s.g.n) : md_pick (cdata s) (md_rep p) v.val = greedyPick s p.1 p.2 v := by
  unfold md_pick greedyPick
  rw [md_lists_cdata, cHardNbr_spec]
  refine md_find_sort _ _ _ fun c _ => ?_
  rw [List.all_eq_true]
  constructor
  · intro h j hj hjD hjc
    have := h j.val (mg_mem_vlist_val.mpr hj)
    rw [md_rep_getD, if_pos hjD, hjc] at this
    simp at this
  · intro h x hx
    obtain ⟨hx', hxS⟩ := mg_mem_vlist.mp hx
    have e := md_rep_getD p ⟨x, hx'⟩
    simp only at e
    rw [e]
    split_ifs with hD
    · have := h _ hxS hD
      simp [this]
    · simp

theorem md_gstep_spec (s : Estimator.Setup) (p : (Fin s.g.n → ℕ) × Finset (Fin s.g.n))
    (v : Fin s.g.n) : md_gstep (cdata s) (md_rep p) v.val = md_rep (gr_step s p v) := by
  unfold md_gstep
  rw [md_pick_spec]
  apply List.ext_getElem
  · simp [md_rep]
  · intro i h1 h2
    have hi : i < s.g.n := by simpa [md_rep] using h2
    simp only [List.getElem_set, md_rep, List.getElem_ofFn, gr_step]
    by_cases hv : v.val = i
    · have e : (⟨i, hi⟩ : Fin s.g.n) = v := Fin.ext hv.symm
      rw [if_pos hv, e]
      simp
    · have e : (⟨i, hi⟩ : Fin s.g.n) ≠ v := fun h => hv (by rw [← h])
      rw [if_neg hv, Function.update_of_ne e]
      simp only [Finset.mem_insert, e, false_or]

theorem md_gfold (s : Estimator.Setup) (l : List (Fin s.g.n)) :
    ∀ p, (l.map Fin.val).foldl (md_gstep (cdata s)) (md_rep p) =
      md_rep (l.foldl (gr_step s) p) := by
  induction l with
  | nil => intro p; rfl
  | cons v l ih =>
    intro p
    rw [List.map_cons, List.foldl_cons, List.foldl_cons, md_gstep_spec, ih]

theorem md_gfold_zero (s : Estimator.Setup) (l : List (Fin s.g.n)) :
    ∀ p : (Fin s.g.n → ℕ) × Finset (Fin s.g.n), (∀ i, i ∉ p.2 → p.1 i = 0) →
      ∀ i, i ∉ (l.foldl (gr_step s) p).2 → (l.foldl (gr_step s) p).1 i = 0 := by
  induction l with
  | nil => intro p hp; exact hp
  | cons v l ih =>
    intro p hp
    rw [List.foldl_cons]
    refine ih _ fun i hi => ?_
    simp only [gr_step, Finset.mem_insert, not_or] at hi ⊢
    rw [Function.update_of_ne hi.1]
    exact hp i hi.2

theorem md_ginit_spec (s : Estimator.Setup) : md_ginit (cdata s) = md_rep (gr_init s) := by
  unfold md_ginit md_rep gr_init
  rw [mg_V_cdata]
  simp only [Finset.notMem_empty, if_false, List.ofFn_const]
  rw [List.map_const', List.length_range]

theorem cGreedyBlank_spec (s : Estimator.Setup) (r : Fin s.g.n) :
    cGreedyBlank (cdata s) r.val = List.ofFn (greedyBlank s r) := by
  unfold cGreedyBlank
  rw [cHardOrder_spec, ← List.map_dropLast, md_ginit_spec, md_gfold, gr_greedyBlank_eq]
  have hz := md_gfold_zero s (hardOrder s r).dropLast (gr_init s) (fun _ _ => rfl)
  unfold md_rep
  rw [List.map_ofFn]
  congr 1
  funext i
  simp only [Function.comp_apply]
  split_ifs with h
  · rfl
  · exact (hz i h).symm

/-! ### Polynomial time of the greedy coloring -/

theorem md_size_nil {β : Type*} [Code β] : size ([] : List β) = 1 := by
  rw [size_list]
  rfl

/-- A list of entries of size at most `K` has size at most `1 + length·(2K+3)`. -/
theorem md_size_list_le {β : Type*} [Code β] (xs : List β) (K : ℕ)
    (h : ∀ x ∈ xs, size x ≤ K) : size xs ≤ 1 + xs.length * (2 * K + 3) := by
  induction xs with
  | nil => rw [md_size_nil]; simp
  | cons x xs ih =>
    have h1 := size_cons_le x xs
    have h2 := ih fun y hy => h y (List.mem_cons_of_mem x hy)
    have h3 := h x List.mem_cons_self
    rw [List.length_cons, Nat.succ_mul]
    omega

section GreedyPT
variable {α : Type*} [Code α]

theorem md_pick_comp {f : α → CData} {st : α → List (Option ℕ)} {v : α → ℕ} (hf : PT f)
    (hst : PT st) (hv : PT v) : PT (fun a => md_pick (f a) (st a) (v a)) := by
  have r11 : PT (fun q : (α × ℕ) × ℕ => q.1.1) := PT.fst (PT.fst PT.id)
  have r12 : PT (fun q : (α × ℕ) × ℕ => q.1.2) := PT.snd (PT.fst PT.id)
  have r2 : PT (fun q : (α × ℕ) × ℕ => q.2) := PT.snd PT.id
  have heq : PT (fun q : (α × ℕ) × ℕ => !decide ((st q.1.1).getD q.2 none = some q.1.2)) :=
    PT.not (PT.dec_eq_of_faithful (Faithful.option Faithful.nat)
      (PT.listGetD (hst.comp r11) r2 (PT.const none)) (PT.some r12))
  have q1 : PT (fun q : α × ℕ => q.1) := PT.fst PT.id
  have hall := PT.all (xs := fun q : α × ℕ => cHardNbr (f q.1) (v q.1))
    (p := fun (q : α × ℕ) (j : ℕ) => !decide ((st q.1).getD j none = some q.2))
    (mg_cHardNbr_comp (hf.comp q1) (hv.comp q1)) heq
  have hl : PT (fun a => (cLists (f a)).getD (v a) []) :=
    PT.listGetD (mg_cLists_comp hf) hv (PT.const [])
  have hfind := PT.find? (xs := fun a => (cLists (f a)).getD (v a) [])
    (p := fun (a : α) (c : ℕ) => (cHardNbr (f a) (v a)).all fun (j : ℕ) =>
      !decide ((st a).getD j none = some c)) hl hall
  exact PT.getD hfind (PT.const 0)

theorem md_gstep_comp {f : α → CData} {st : α → List (Option ℕ)} {v : α → ℕ} (hf : PT f)
    (hst : PT st) (hv : PT v) : PT (fun a => md_gstep (f a) (st a) (v a)) :=
  PT.set hst hv (PT.some (md_pick_comp hf hst hv))

theorem md_pick_mem (d : CData) (st : List (Option ℕ)) (v : ℕ) :
    md_pick d st v = 0 ∨ ∃ l ∈ cLists d, md_pick d st v ∈ l := by
  unfold md_pick
  cases h : ((cLists d).getD v []).find? fun c =>
      (cHardNbr d v).all fun j => !decide (st.getD j none = some c) with
  | none => left; rfl
  | some c =>
    right
    have hc := List.mem_of_find?_eq_some h
    rw [List.getD_eq_getElem?_getD] at hc
    cases h' : (cLists d)[v]? with
    | none => rw [h'] at hc; simp at hc
    | some l =>
      rw [h'] at hc
      exact ⟨l, List.mem_of_getElem? h', hc⟩

/-- **The greedy coloring is polynomial time.** -/
theorem cGreedyBlank_pt : PT (fun p : CData × ℕ => cGreedyBlank p.1 p.2) := by
  have p1 : PT (fun p : CData × ℕ => p.1) := PT.fst PT.id
  have p2 : PT (fun p : CData × ℕ => p.2) := PT.snd PT.id
  have ho := mg_cHardOrder_comp p1 p2
  have hxs : PT (fun p : CData × ℕ => (cHardOrder p.1 p.2).dropLast) :=
    (PT.take (PT.sub (PT.length ho) (PT.const 1)) ho).congr fun _ => List.dropLast_eq_take.symm
  have h0 : PT (fun p : CData × ℕ => md_ginit p.1) :=
    PT.map (xs := fun p : CData × ℕ => mg_V p.1) (f := fun _ _ => (none : Option ℕ))
      (mg_V_comp p1) (PT.const none)
  have hf : PT (fun q : (CData × ℕ) × List (Option ℕ) × ℕ => md_gstep q.1.1 q.2.1 q.2.2) :=
    md_gstep_comp (PT.fst (PT.fst PT.id)) (PT.fst (PT.snd PT.id)) (PT.snd (PT.snd PT.id))
  let P : CData × ℕ → List (Option ℕ) → Prop := fun p st =>
    st.length = (cAdj p.1).length ∧ ∀ o ∈ st, ∀ c, o = some c → c = 0 ∨ ∃ l ∈ cLists p.1, c ∈ l
  have hP0 : ∀ p : CData × ℕ, P p (md_ginit p.1) := by
    intro p
    refine ⟨by simp [md_ginit, mg_V], fun o ho c hc => ?_⟩
    simp only [md_ginit, List.mem_map] at ho
    obtain ⟨_, _, rfl⟩ := ho
    cases hc
  have hP : ∀ (p : CData × ℕ) (st : List (Option ℕ)) (v : ℕ),
      v ∈ (cHardOrder p.1 p.2).dropLast → P p st → P p (md_gstep p.1 st v) := by
    intro p st v _ hst
    refine ⟨by rw [md_gstep, List.length_set]; exact hst.1, fun o ho c hc => ?_⟩
    rcases List.mem_or_eq_of_mem_set ho with ho | ho
    · exact hst.2 o ho c hc
    · rw [ho, Option.some.injEq] at hc
      rw [← hc]
      exact md_pick_mem _ _ _
  obtain ⟨B, hB⟩ := (PB.const 1).add (((mg_cAdj_comp p1).size_le).mul
    (((PB.const 2).mul ((mg_cLists_comp p1).size_le.add (PB.const 2))).add (PB.const 3)))
  have hg : ∃ B : Bit.Budget, ∀ (p : CData × ℕ) (st : List (Option ℕ)), P p st →
      size st ≤ B.atSize (size p) := by
    refine ⟨B, fun p st hst => ?_⟩
    have hK : ∀ o ∈ st, size o ≤ size (cLists p.1) + 2 := by
      intro o ho
      cases o with
      | none => rw [size_none]; omega
      | some c =>
        rw [size_some]
        rcases hst.2 _ ho c rfl with h | ⟨l, hl, hc⟩
        · rw [h, size_nat]; simp
        · have h1 := size_elem_le hc
          have h2 := size_elem_le hl
          omega
    have h1 := md_size_list_le st _ hK
    have h2 := length_le_size (cAdj p.1)
    have h3 := hB p
    beta_reduce at h3
    rw [hst.1] at h1
    have h4 : (cAdj p.1).length * (2 * (size (cLists p.1) + 2) + 3) ≤
        size (cAdj p.1) * (2 * (size (cLists p.1) + 2) + 3) := Nat.mul_le_mul_right _ h2
    omega
  have hfold := PT.foldl_inv (xs := fun p : CData × ℕ => (cHardOrder p.1 p.2).dropLast)
    (s₀ := fun p => md_ginit p.1) (f := fun (p : CData × ℕ) st v => md_gstep p.1 st v)
    P hxs h0 hf hP0 hP hg
  have hres := PT.map (xs := fun p : CData × ℕ =>
      (cHardOrder p.1 p.2).dropLast.foldl (md_gstep p.1) (md_ginit p.1))
    (f := fun _ (o : Option ℕ) => o.getD 0) hfold (PT.getD (PT.snd PT.id) (PT.const 0))
  exact hres

end GreedyPT

/-! ## The layered echelon bases on lists -/

/-- The flattened trivial row of `v`: `1` at the hard neighbours of `v`, then minus the sum of
the tokens `tok a` of the list of `v`. -/
def md_row (d : CData) (tok : ℕ → ℚ) (v : ℕ) : List ℚ :=
  (mg_V d).map (fun i => if i ∈ cHardNbr d v then (1 : ℚ) else 0) ++
    [-(((cLists d).getD v []).map tok).sum]

/-- Exchange the coordinates `a` and `b`. -/
def md_sw (a b : ℕ) (x : List ℚ) : List ℚ := (x.set a (x.getD b 0)).set b (x.getD a 0)

/-- The layered echelon bases, with the tokens `tok` of the colors. -/
def md_lb (d : CData) (tok : ℕ → ℚ) (C : List ℕ) : ℕ → ℕ → List (ℕ × List ℚ)
  | 0, v => cRrefOf [md_row d tok v]
  | ℓ + 1, v => cRrefOf (md_row d tok v :: ((cHardNbr d v).filter fun u => decide (u ∈ C)).flatMap
      fun u => (md_lb d tok C ℓ u).map fun pb => md_sw v u pb.2)

/-- **The layered echelon bases** with the tokens `2^a` of `layerBasis`. -/
def cLayerBasis (d : CData) (C : List ℕ) : ℕ → ℕ → List (ℕ × List ℚ) :=
  md_lb d (fun a => (2 : ℚ) ^ a) C

theorem md_sw_spec {n : ℕ} (a b : Fin n) (f : Fin (n + 1) → ℚ) :
    md_sw a.val b.val (List.ofFn f) =
      List.ofFn (fun k => f (Equiv.swap (Fin.castSucc a) (Fin.castSucc b) k)) := by
  apply List.ext_getElem
  · simp [md_sw]
  · intro i h1 h2
    have hi : i < n + 1 := by simpa using h2
    simp only [md_sw, List.getElem_set, List.getElem_ofFn]
    have ea := md_getD_ofFn' f 0 (by omega : a.val < n + 1)
    have eb := md_getD_ofFn' f 0 (by omega : b.val < n + 1)
    simp only [ea, eb]
    rw [Equiv.swap_apply_def]
    by_cases hb : b.val = i <;> by_cases ha : a.val = i
    · subst hb
      have e : (⟨b.val, hi⟩ : Fin (n + 1)) = Fin.castSucc a := Fin.ext ha.symm
      rw [if_pos rfl, if_pos e]
      congr 1
      exact Fin.ext (by simp [ha])
    · subst hb
      have e1 : (⟨b.val, hi⟩ : Fin (n + 1)) ≠ Fin.castSucc a := fun h => ha (by
        have := congrArg Fin.val h; simp at this; omega)
      have e2 : (⟨b.val, hi⟩ : Fin (n + 1)) = Fin.castSucc b := Fin.ext rfl
      rw [if_pos rfl, if_neg e1, if_pos e2]
      rfl
    · subst ha
      have e1 : (⟨a.val, hi⟩ : Fin (n + 1)) = Fin.castSucc a := Fin.ext rfl
      rw [if_neg hb, if_pos rfl, if_pos e1]
      rfl
    · have e1 : (⟨i, hi⟩ : Fin (n + 1)) ≠ Fin.castSucc a := fun h => ha (by
        have := congrArg Fin.val h; simp at this; omega)
      have e2 : (⟨i, hi⟩ : Fin (n + 1)) ≠ Fin.castSucc b := fun h => hb (by
        have := congrArg Fin.val h; simp at this; omega)
      rw [if_neg hb, if_neg ha, if_neg e1, if_neg e2]

theorem md_ofFn_flatRow {n : ℕ} (p : (Fin n → ℚ) × ℚ) :
    List.ofFn (flatRow p) = List.ofFn p.1 ++ [p.2] := by
  rw [List.ofFn_succ', List.concat_eq_append]
  simp only [da_flatRow_castSucc, da_flatRow_last]

theorem md_range_map_ofFn {β : Type*} (n : ℕ) (g : ℕ → β) :
    (List.range n).map g = List.ofFn (fun i : Fin n => g i.val) := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp

theorem md_row_spec (s : Estimator.Setup) (tok : ℕ → ℚ) (Lst : Fin s.g.n → Finset ℕ)
    (v : Fin s.g.n)
    (htok : (((cLists (cdata s)).getD v.val []).map tok).sum = ∑ a ∈ Lst v, (2 : ℚ) ^ a) :
    md_row (cdata s) tok v.val = List.ofFn (flatRow (rowOf (hardNbr s) Lst v [])) := by
  rw [md_ofFn_flatRow, md_row, htok, mg_V_cdata, md_range_map_ofFn]
  simp only [rowOf, wend_nil, wpermAux_nil, Equiv.Perm.coe_one, Finset.image_id]
  congr 2
  funext i
  rw [cHardNbr_spec]
  simp only [mg_mem_vlist_val]

/-- The neighbours of `v` inside `C`, in increasing order. -/
theorem md_nbrs_cdata (s : Estimator.Setup) (C : Finset (Fin s.g.n)) (v : Fin s.g.n) :
    (cHardNbr (cdata s) v.val).filter (fun u => decide (u ∈ vlist C)) =
      (((hardNbr s v).filter (· ∈ C)).sort (· ≤ ·)).map Fin.val := by
  have h := mg_eq_vlist (S := (hardNbr s v).filter (· ∈ C))
    (l := (cHardNbr (cdata s) v.val).filter (fun u => decide (u ∈ vlist C)))
    (by rw [cHardNbr_spec]; exact (mg_vlist_pairwise _).filter _) fun x => by
      rw [List.mem_filter, cHardNbr_spec, mg_mem_vlist, decide_eq_true_eq, mg_mem_vlist]
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨⟨hx, h1⟩, ⟨_, h2⟩⟩
        exact ⟨hx, h1, h2⟩
      · rintro ⟨hx, h1, h2⟩
        exact ⟨⟨hx, h1⟩, ⟨hx, h2⟩⟩
  exact h

/-- The generators of the layer `ℓ` at `v`. -/
def md_gu (d : CData) (tok : ℕ → ℚ) (C : List ℕ) : ℕ → ℕ → List (List ℚ)
  | 0, v => [md_row d tok v]
  | ℓ + 1, v => md_row d tok v :: ((cHardNbr d v).filter fun u => decide (u ∈ C)).flatMap
      fun u => (md_lb d tok C ℓ u).map fun pb => md_sw v u pb.2

theorem md_lb_eq (d : CData) (tok : ℕ → ℚ) (C : List ℕ) (ℓ v : ℕ) :
    md_lb d tok C ℓ v = cRrefOf (md_gu d tok C ℓ v) := by
  cases ℓ <;> rfl

/-- The generators of `layerBasis`. -/
def md_GU {n : ℕ} (nb : Fin n → Finset (Fin n)) (Lst : Fin n → Finset ℕ) (C : Finset (Fin n)) :
    ℕ → Fin n → List (Fin (n + 1) → ℚ)
  | 0, v => [flatRow (rowOf nb Lst v [])]
  | ℓ + 1, v => flatRow (rowOf nb Lst v []) :: (((nb v).filter (· ∈ C)).sort (· ≤ ·)).flatMap
      (fun v₁ => (layerBasis nb Lst C ℓ v₁).map
        (fun pb k => pb.2 (Equiv.swap (Fin.castSucc v) (Fin.castSucc v₁) k)))

theorem md_GU_eq {n : ℕ} (nb : Fin n → Finset (Fin n)) (Lst : Fin n → Finset ℕ)
    (C : Finset (Fin n)) (ℓ : ℕ) (v : Fin n) :
    layerBasis nb Lst C ℓ v = rrefOf (md_GU nb Lst C ℓ v) := by
  cases ℓ with
  | zero => rw [da_layerBasis_zero]; rfl
  | succ ℓ => rw [da_layerBasis_succ_perm]; rfl

/-- **Generic correspondence**: with tokens whose list sums are the token sums of `Lst`, the
generators and the bases of the list computation are those of `layerBasis … Lst`. -/
theorem md_lb_spec (s : Estimator.Setup) (tok : ℕ → ℚ) (Lst : Fin s.g.n → Finset ℕ)
    (htok : ∀ v : Fin s.g.n,
      (((cLists (cdata s)).getD v.val []).map tok).sum = ∑ a ∈ Lst v, (2 : ℚ) ^ a)
    (C : Finset (Fin s.g.n)) (ℓ : ℕ) :
    ∀ v : Fin s.g.n, md_gu (cdata s) tok (vlist C) ℓ v.val =
        (md_GU (hardNbr s) Lst C ℓ v).map List.ofFn ∧
      md_lb (cdata s) tok (vlist C) ℓ v.val = (layerBasis (hardNbr s) Lst C ℓ v).map md_cv := by
  induction ℓ with
  | zero =>
    intro v
    have hg : md_gu (cdata s) tok (vlist C) 0 v.val = (md_GU (hardNbr s) Lst C 0 v).map List.ofFn := by
      simp only [md_gu, md_GU, List.map_cons, List.map_nil]
      rw [md_row_spec s tok Lst v (htok v)]
    refine ⟨hg, ?_⟩
    rw [md_lb_eq, hg, md_GU_eq, cRrefOf_spec]
    rfl
  | succ ℓ ih =>
    intro v
    have hg : md_gu (cdata s) tok (vlist C) (ℓ + 1) v.val =
        (md_GU (hardNbr s) Lst C (ℓ + 1) v).map List.ofFn := by
      simp only [md_gu, md_GU, List.map_cons]
      rw [md_row_spec s tok Lst v (htok v), md_nbrs_cdata, List.flatMap_map, List.map_flatMap]
      congr 1
      refine List.flatMap_congr fun u _ => ?_
      rw [(ih u).2, List.map_map, List.map_map]
      refine List.map_congr_left fun pb _ => ?_
      simp only [Function.comp_apply, md_cv]
      exact md_sw_spec v u pb.2
    refine ⟨hg, ?_⟩
    rw [md_lb_eq, hg, md_GU_eq, cRrefOf_spec]
    rfl

theorem md_htok_pow (s : Estimator.Setup) (v : Fin s.g.n) :
    (((cLists (cdata s)).getD v.val []).map fun a => (2 : ℚ) ^ a).sum =
      ∑ a ∈ s.g.L v, (2 : ℚ) ^ a := by
  rw [md_lists_cdata, ← List.sum_toFinset _ (Finset.sort_nodup _ _), Finset.sort_toFinset]

/-- **The layered bases on the parsed data are `layerBasis`.** -/
theorem cLayerBasis_spec (s : Estimator.Setup) (C : Finset (Fin s.g.n)) (ℓ : ℕ) (v : Fin s.g.n) :
    cLayerBasis (cdata s) (vlist C) ℓ v.val =
      (layerBasis (hardNbr s) s.g.L C ℓ v).map (fun pb => (pb.1.val, List.ofFn pb.2)) :=
  (md_lb_spec s _ s.g.L (md_htok_pow s) C ℓ v).2

/-! ## Size of the intermediate echelon bases

Every intermediate basis of `rrefOf G` is the echelon basis of a prefix of `G`.  Clearing the
denominators of the generators (`md_clear`) and applying the Cramer bound
`rref_entry_bound` bounds its entries, hence its size (`md_size_basis`). -/

theorem md_abs_le_num (q : ℚ) : |q| ≤ |(q.num : ℚ)| := by
  have hd : (1 : ℚ) ≤ q.den := by exact_mod_cast q.den_pos
  have h : |q| * q.den = |(q.num : ℚ)| := by
    rw [← Rat.mul_den_eq_num q, abs_mul, Nat.abs_cast]
  calc |q| = |q| * 1 := (mul_one _).symm
    _ ≤ |q| * q.den := mul_le_mul_of_nonneg_left hd (abs_nonneg _)
    _ = _ := h

/-- Clear the denominators of a rational vector. -/
def md_clear {m : ℕ} (g : Fin m → ℚ) : Fin m → ℚ := ((∏ i, (g i).den : ℕ) : ℚ) • g

theorem md_clear_int {m : ℕ} (g : Fin m → ℚ) (E : ℕ)
    (hE : ∀ i, (g i).num.natAbs ≤ E ∧ (g i).den ≤ E) (i : Fin m) :
    (md_clear g i).den = 1 ∧ |md_clear g i| ≤ ((E ^ (m + 1) : ℕ) : ℚ) := by
  have hprod := Finset.mul_prod_erase Finset.univ (fun j => (g j).den) (Finset.mem_univ i)
  have hval : md_clear g i =
      (((∏ j ∈ Finset.univ.erase i, (g j).den : ℕ) * (g i).num : ℤ) : ℚ) := by
    simp only [md_clear, Pi.smul_apply, smul_eq_mul]
    rw [← hprod]
    push_cast
    rw [mul_comm ((g i).den : ℚ) _, mul_assoc, Rat.den_mul_eq_num]
  refine ⟨by rw [hval]; exact Rat.den_intCast _, ?_⟩
  have hD : (∏ j, (g j).den) ≤ E ^ m := by
    have := Finset.prod_le_pow_card Finset.univ (fun j => (g j).den) E (fun j _ => (hE j).2)
    simpa using this
  have hgi : |g i| ≤ (E : ℚ) := by
    refine (md_abs_le_num _).trans ?_
    rw [← Int.cast_abs, Int.abs_eq_natAbs]
    exact_mod_cast (hE i).1
  simp only [md_clear, Pi.smul_apply, smul_eq_mul, abs_mul, Nat.abs_cast]
  calc ((∏ j, (g j).den : ℕ) : ℚ) * |g i| ≤ ((E ^ m : ℕ) : ℚ) * E :=
        mul_le_mul (by exact_mod_cast hD) hgi (abs_nonneg _) (by positivity)
    _ = ((E ^ (m + 1) : ℕ) : ℚ) := by push_cast; ring

theorem md_span_clear {m : ℕ} (G : List (Fin m → ℚ)) :
    Submodule.span ℚ {v | v ∈ G.map md_clear} = Submodule.span ℚ {v | v ∈ G} := by
  apply le_antisymm
  · rw [Submodule.span_le]
    intro v hv
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hv
    exact Submodule.smul_mem _ _ (Submodule.subset_span hg)
  · rw [Submodule.span_le]
    intro g hg
    have hD : ((∏ i, (g i).den : ℕ) : ℚ) ≠ 0 := by
      have : (∏ i, (g i).den) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => (g i).den_nz
      exact_mod_cast this
    have hmem : md_clear g ∈ Submodule.span ℚ {v | v ∈ G.map md_clear} :=
      Submodule.subset_span (List.mem_map.mpr ⟨g, hg, rfl⟩)
    have e : g = ((∏ i, (g i).den : ℕ) : ℚ)⁻¹ • md_clear g := by
      rw [md_clear, smul_smul, inv_mul_cancel₀ hD, one_smul]
    rw [SetLike.mem_coe, e]
    exact Submodule.smul_mem _ _ hmem

/-- **Cramer bound for rational generators.** -/
theorem md_rref_bound {m : ℕ} (G : List (Fin m → ℚ)) (E : ℕ) (hE : 1 ≤ E)
    (hG : ∀ g ∈ G, ∀ i, (g i).num.natAbs ≤ E ∧ (g i).den ≤ E) :
    ∀ pb ∈ rrefOf G, ∀ i, (pb.2 i).num.natAbs ≤ m.factorial * (E ^ (m + 1)) ^ m ∧
      (pb.2 i).den ≤ m.factorial * (E ^ (m + 1)) ^ m := by
  have hB := isRref_rrefOf G
  have hspan : rrefSpan (rrefOf G) = Submodule.span ℚ {v | v ∈ G.map md_clear} := by
    rw [rrefSpan_rrefOf, md_span_clear]
  have hG' : ∀ g ∈ {v | v ∈ G.map md_clear}, ∀ i,
      (g i).den = 1 ∧ |g i| ≤ ((E ^ (m + 1) : ℕ) : ℚ) := by
    intro g hg i
    obtain ⟨g0, hg0, rfl⟩ := List.mem_map.mp hg
    exact md_clear_int g0 E (hG g0 hg0) i
  have hlen := length_le hB
  have hK : 1 ≤ E ^ (m + 1) := Nat.one_le_pow _ _ hE
  have hmono : (rrefOf G).length.factorial * (E ^ (m + 1)) ^ (rrefOf G).length ≤
      m.factorial * (E ^ (m + 1)) ^ m :=
    Nat.mul_le_mul (Nat.factorial_le hlen) (Nat.pow_le_pow_right hK hlen)
  intro pb hpb i
  obtain ⟨h1, h2⟩ := rref_entry_bound hB hspan hG' pb hpb i
  exact ⟨h1.trans hmono, h2.trans hmono⟩

theorem md_size_ofFn_le {m : ℕ} (f : Fin m → ℚ) (T : ℕ)
    (hf : ∀ i, (f i).num.natAbs < 2 ^ T ∧ (f i).den < 2 ^ T) :
    size (List.ofFn f) ≤ 1 + m * (8 * T + 9) := by
  have h := md_size_list_le (List.ofFn f) (4 * T + 3) fun q hq => by
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hq
    rw [size_rat]
    have h1 := Nat.size_le.mpr (hf i).1
    have h2 := Nat.size_le.mpr (hf i).2
    omega
  rw [List.length_ofFn] at h
  calc _ ≤ _ := h
    _ = _ := by ring

/-- The size bound of an echelon basis of `ℚ^m` with entries below `2^T`. -/
def md_S (m T : ℕ) : ℕ := 1 + m * (2 * (2 * (2 * m + 1) + (1 + m * (8 * T + 9)) + 1) + 3)

theorem md_size_basis {m : ℕ} (B : List (Fin m × (Fin m → ℚ))) (hB : IsRref B) (T : ℕ)
    (hT : ∀ pb ∈ B, ∀ i, (pb.2 i).num.natAbs < 2 ^ T ∧ (pb.2 i).den < 2 ^ T) :
    size (B.map md_cv) ≤ md_S m T := by
  have h := md_size_list_le (B.map md_cv) (2 * (2 * m + 1) + (1 + m * (8 * T + 9)) + 1)
    fun x hx => by
      obtain ⟨pb, hpb, rfl⟩ := List.mem_map.mp hx
      show size (pb.1.val, List.ofFn pb.2) ≤ _
      rw [size_pair, size_nat]
      have h1 : pb.1.val.size ≤ m := (natSize_le_self _).trans pb.1.2.le
      have h2 := md_size_ofFn_le pb.2 T (hT pb hpb)
      omega
  rw [List.length_map] at h
  have hl := length_le hB
  calc _ ≤ _ := h
    _ ≤ _ := Nat.add_le_add_left (Nat.mul_le_mul_right _ hl) _

theorem md_fact_le (m : ℕ) : m.factorial ≤ 2 ^ (m * m) :=
  calc m.factorial ≤ m ^ m := Nat.factorial_le_pow m
    _ ≤ (2 ^ m) ^ m := Nat.pow_le_pow_left Nat.lt_two_pow_self.le m
    _ = 2 ^ (m * m) := (pow_mul 2 m m).symm

/-- The bit bound of the entries, for `ℚ^m` and colors at most `M`. -/
def md_Tb (m M : ℕ) : ℕ := m * m + (m * m + (M + 1) * m) * (m + 1) * m + 1

theorem md_X_lt (m M : ℕ) :
    m.factorial * ((m.factorial * (2 ^ (M + 1)) ^ m) ^ (m + 1)) ^ m < 2 ^ md_Tb m M := by
  have hE : m.factorial * (2 ^ (M + 1)) ^ m ≤ 2 ^ (m * m + (M + 1) * m) := by
    rw [pow_add 2 (m * m) ((M + 1) * m), pow_mul 2 (M + 1) m]
    exact Nat.mul_le_mul_right _ (md_fact_le m)
  have h2 : ((m.factorial * (2 ^ (M + 1)) ^ m) ^ (m + 1)) ^ m ≤
      2 ^ ((m * m + (M + 1) * m) * (m + 1) * m) := by
    rw [pow_mul, pow_mul]
    exact Nat.pow_le_pow_left (Nat.pow_le_pow_left hE _) _
  calc _ ≤ 2 ^ (m * m) * 2 ^ ((m * m + (M + 1) * m) * (m + 1) * m) :=
        Nat.mul_le_mul (md_fact_le m) h2
    _ = 2 ^ (m * m + (m * m + (M + 1) * m) * (m + 1) * m) := (pow_add _ _ _).symm
    _ < 2 ^ md_Tb m M := Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self _)

/-! ## Compressed colors

Colors are binary numbers, so the tokens `2^a` of the colors themselves can be exponentially
long.  The machine renames every color `c` to its position `md_phi d c` in the flattened lists
of the input, which is injective on the colors occurring there and at most the total length
of the lists. -/

/-- The flattened lists of the input. -/
def md_F (d : CData) : List ℕ := (cLists d).flatten

/-- The position of the first occurrence of `c` in the flattened lists. -/
def md_phi (d : CData) (c : ℕ) : ℕ := ((md_F d).takeWhile fun x => !decide (x = c)).length

/-- The compressed token of a color. -/
def md_tokZ (d : CData) (c : ℕ) : ℚ := (2 : ℚ) ^ md_phi d c

theorem md_phi_le (d : CData) (c : ℕ) : md_phi d c ≤ (md_F d).length :=
  (List.takeWhile_sublist _).length_le

theorem md_takeWhile_ne_getElem (l : List ℕ) (c : ℕ) (hc : c ∈ l) :
    ∃ h : (l.takeWhile fun x => !decide (x = c)).length < l.length,
      l[(l.takeWhile fun x => !decide (x = c)).length] = c := by
  induction l with
  | nil => simp at hc
  | cons a t ih =>
    by_cases ha : a = c
    · subst ha
      refine ⟨by simp, ?_⟩
      simp
    · have hct : c ∈ t := by
        rcases List.mem_cons.mp hc with h | h
        · exact absurd h.symm ha
        · exact h
      obtain ⟨h1, h2⟩ := ih hct
      have e : ((a :: t).takeWhile fun x => !decide (x = c)).length =
          (t.takeWhile fun x => !decide (x = c)).length + 1 := by
        rw [List.takeWhile_cons, if_pos (by simpa using ha), List.length_cons]
      refine ⟨by rw [e, List.length_cons]; omega, ?_⟩
      simp only [e, List.getElem_cons_succ]
      exact h2

theorem md_phi_inj (d : CData) {c₁ c₂ : ℕ} (h₁ : c₁ ∈ md_F d) (h₂ : c₂ ∈ md_F d)
    (h : md_phi d c₁ = md_phi d c₂) : c₁ = c₂ := by
  obtain ⟨k₁, e₁⟩ := md_takeWhile_ne_getElem _ _ h₁
  obtain ⟨k₂, e₂⟩ := md_takeWhile_ne_getElem _ _ h₂
  unfold md_phi at h
  rw [← e₁, ← e₂]
  simp only [h]

theorem md_mem_F (s : Estimator.Setup) {v : Fin s.g.n} {c : ℕ} (hc : c ∈ s.g.L v) :
    c ∈ md_F (cdata s) := by
  unfold md_F
  rw [List.mem_flatten]
  refine ⟨(s.g.L v).sort (· ≤ ·), ?_, (Finset.mem_sort _).mpr hc⟩
  rw [cLists_cdata]
  exact List.mem_of_getElem? (getElem?_parsedLists s.g v)

/-- The compressed lists. -/
def md_LZ (s : Estimator.Setup) (v : Fin s.g.n) : Finset ℕ := (s.g.L v).image (md_phi (cdata s))

theorem md_injOn (s : Estimator.Setup) (v : Fin s.g.n) :
    Set.InjOn (md_phi (cdata s)) (s.g.L v : Set ℕ) :=
  fun _ h₁ _ h₂ h => md_phi_inj _ (md_mem_F s h₁) (md_mem_F s h₂) h

theorem md_htokZ (s : Estimator.Setup) (v : Fin s.g.n) :
    (((cLists (cdata s)).getD v.val []).map (md_tokZ (cdata s))).sum =
      ∑ a ∈ md_LZ s v, (2 : ℚ) ^ a := by
  rw [md_lists_cdata, ← List.sum_toFinset _ (Finset.sort_nodup _ _), Finset.sort_toFinset,
    md_LZ, Finset.sum_image (md_injOn s v)]
  rfl

theorem md_LZ_le (s : Estimator.Setup) (v : Fin s.g.n) :
    ∀ a ∈ md_LZ s v, a ≤ (md_F (cdata s)).length := by
  intro a ha
  obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp ha
  exact md_phi_le _ _

/-! ## The machine: guarded insertions, all layers at once

The machine keeps one basis per vertex of `C` and computes the layers `0, …, |C| - 1` in
rounds.  Every insertion is skipped if its result is larger than the bound `md_Sd d`, so the
state stays polynomially small on every input; on the parsed data no insertion is ever
skipped (`md_guard`). -/

/-- An insertion that is skipped when its result is larger than `S`. -/
def md_insG (S : ℕ) (B : List (ℕ × List ℚ)) (c : List ℚ) : List (ℕ × List ℚ) :=
  if size (cRrefInsert B c) ≤ S then cRrefInsert B c else B

/-- The guarded echelon basis of a list of vectors. -/
def md_rrefG (S : ℕ) (G : List (List ℚ)) : List (ℕ × List ℚ) := G.foldl (md_insG S) []

/-- The position of `u` in `C`. -/
def md_idx (C : List ℕ) (u : ℕ) : ℕ := (C.takeWhile fun x => !decide (x = u)).length

/-- The generators at `v` of the next layer, read from the bases `st` of the current layer. -/
def md_gens (d : CData) (tok : ℕ → ℚ) (C : List ℕ) (st : List (List (ℕ × List ℚ))) (v : ℕ) :
    List (List ℚ) :=
  md_row d tok v :: ((cHardNbr d v).filter fun u => decide (u ∈ C)).flatMap fun u =>
    (st.getD (md_idx C u) []).map fun pb => md_sw v u pb.2

/-- One round: the next layer at every vertex of `C`. -/
def md_lstep (d : CData) (tok : ℕ → ℚ) (S : ℕ) (C : List ℕ) (st : List (List (ℕ × List ℚ))) :
    List (List (ℕ × List ℚ)) :=
  C.map fun v => md_rrefG S (md_gens d tok C st v)

/-- The layer `0` at every vertex of `C`. -/
def md_linit (d : CData) (tok : ℕ → ℚ) (S : ℕ) (C : List ℕ) : List (List (ℕ × List ℚ)) :=
  C.map fun v => md_rrefG S [md_row d tok v]

/-- The layer `k` at every vertex of `C`. -/
def md_layers (d : CData) (tok : ℕ → ℚ) (S : ℕ) (C : List ℕ) (k : ℕ) :
    List (List (ℕ × List ℚ)) :=
  (md_lstep d tok S C)^[k] (md_linit d tok S C)

/-- The size bound used by the machine. -/
def md_Sd (d : CData) : ℕ :=
  md_S ((cAdj d).length + 1) (md_Tb ((cAdj d).length + 1) (md_F d).length)

/-- The basis of the last layer at the head of `C`, with compressed tokens. -/
def md_fin (d : CData) (C : List ℕ) : List (ℕ × List ℚ) :=
  (md_layers d (md_tokZ d) (md_Sd d) C (C.length - 1)).headD []

/-- **The decision for one component** (given as its sorted vertex list): every basis vector of
the last layer at the root vanishes on the greedy one-blank coloring, with compressed colors. -/
def cFailedComp (d : CData) (C : List ℕ) : Bool :=
  (md_fin d C).all fun pb =>
    decide (cEvalX ((cGreedyBlank d (C.headD 0)).map (md_phi d)) pb.2 = 0)

/-- **The failed components.** -/
def cFailed (d : CData) : List (List ℕ) := (cComps d).filter (cFailedComp d)

theorem md_foldG_eq (S : ℕ) : ∀ (G : List (List ℚ)) (B : List (ℕ × List ℚ)),
    (∀ k, size ((G.take k).foldl cRrefInsert B) ≤ S) →
      G.foldl (md_insG S) B = G.foldl cRrefInsert B := by
  intro G
  induction G with
  | nil => intro B _; rfl
  | cons c G ih =>
    intro B h
    rw [List.foldl_cons, List.foldl_cons]
    have h1 : md_insG S B c = cRrefInsert B c := by
      have := h 1
      simp only [List.take_succ_cons, List.take_zero, List.foldl_cons, List.foldl_nil] at this
      rw [md_insG, if_pos this]
    rw [h1]
    exact ih _ fun k => by
      have := h (k + 1)
      simpa only [List.take_succ_cons, List.foldl_cons] using this

theorem md_rrefG_eq (S : ℕ) (G : List (List ℚ)) (h : ∀ k, size (cRrefOf (G.take k)) ≤ S) :
    md_rrefG S G = cRrefOf G := md_foldG_eq S G [] h

theorem md_getD_idx {β : Type*} (C : List ℕ) (g : ℕ → List β) {u : ℕ} (hu : u ∈ C) :
    (C.map g).getD (md_idx C u) [] = g u := by
  obtain ⟨h, e⟩ := md_takeWhile_ne_getElem C u hu
  unfold md_idx
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem h, e]
  rfl

theorem md_layers_eq (d : CData) (tok : ℕ → ℚ) (S : ℕ) (C : List ℕ) (k : ℕ)
    (h : ∀ k' ≤ k, ∀ v ∈ C, ∀ j, size (cRrefOf ((md_gu d tok C k' v).take j)) ≤ S) :
    md_layers d tok S C k = C.map (md_lb d tok C k) := by
  induction k with
  | zero =>
    unfold md_layers md_linit
    rw [Function.iterate_zero_apply]
    refine List.map_congr_left fun v hv => ?_
    exact md_rrefG_eq S [md_row d tok v] (h 0 le_rfl v hv)
  | succ k ih =>
    unfold md_layers at ih ⊢
    rw [Function.iterate_succ_apply', ih fun k' hk' => h k' (by omega)]
    unfold md_lstep
    refine List.map_congr_left fun v hv => ?_
    have hg : md_gens d tok C (C.map (md_lb d tok C k)) v = md_gu d tok C (k + 1) v := by
      unfold md_gens md_gu
      congr 1
      refine List.flatMap_congr fun u hu => ?_
      rw [md_getD_idx C _ (by simpa using (List.mem_filter.mp hu).2)]
    rw [hg, md_rrefG_eq S _ (h (k + 1) le_rfl v hv), md_lb_eq]

theorem md_int_bound {q : ℚ} {K : ℕ} (hd : q.den = 1) (h : |q| ≤ (K : ℚ)) :
    q.num.natAbs ≤ K := by
  have e : (q.num : ℚ) = q := Rat.coe_int_num_of_den_eq_one hd
  rw [← e] at h
  have h' : |q.num| ≤ (K : ℤ) := by exact_mod_cast h
  rw [Int.abs_eq_natAbs] at h'
  exact_mod_cast h'

/-- **No insertion is skipped on the parsed data.** -/
theorem md_guard (s : Estimator.Setup) (C : Finset (Fin s.g.n)) (k v : ℕ) (hv : v ∈ vlist C)
    (j : ℕ) :
    size (cRrefOf ((md_gu (cdata s) (md_tokZ (cdata s)) (vlist C) k v).take j)) ≤
      md_Sd (cdata s) := by
  obtain ⟨hvn, hvC⟩ := mg_mem_vlist.mp hv
  have hspec := (md_lb_spec s (md_tokZ (cdata s)) (md_LZ s) (md_htokZ s) C k ⟨v, hvn⟩).1
  simp only at hspec
  rw [hspec, ← List.map_take, cRrefOf_spec]
  set M := (md_F (cdata s)).length with hM
  set E := (s.g.n + 1).factorial * (2 ^ (M + 1)) ^ (s.g.n + 1) with hEdef
  have hE1 : 2 ^ (M + 1) ≤ E :=
    (Nat.le_self_pow (by omega) _).trans (Nat.le_mul_of_pos_left _ (Nat.factorial_pos _))
  have hMb : ∀ w ∈ C, ∀ a ∈ md_LZ s w, a ≤ M := fun w _ => md_LZ_le s w
  have hrow : ∀ w ∈ C, ∀ i, (flatRow (rowOf (hardNbr s) (md_LZ s) w []) i).num.natAbs ≤ E ∧
      (flatRow (rowOf (hardNbr s) (md_LZ s) w []) i).den ≤ E := by
    intro w hw i
    obtain ⟨h1, h2⟩ := da_flatRow_rowOf_bound (hardNbr s) (md_LZ s) M hMb hw
      (l := []) (by simp) i
    exact ⟨(md_int_bound h1 h2).trans hE1, by rw [h1]; exact (Nat.one_le_two_pow).trans hE1⟩
  have hGU : ∀ g ∈ md_GU (hardNbr s) (md_LZ s) C k ⟨v, hvn⟩, ∀ i,
      (g i).num.natAbs ≤ E ∧ (g i).den ≤ E := by
    cases k with
    | zero =>
      intro g hg i
      simp only [md_GU, List.mem_singleton] at hg
      rw [hg]
      exact hrow _ hvC i
    | succ k =>
      intro g hg i
      simp only [md_GU, List.mem_cons, List.mem_flatMap, List.mem_map] at hg
      rcases hg with hg | ⟨v₁, hv₁, pb, hpb, rfl⟩
      · rw [hg]; exact hrow _ hvC i
      · rw [Finset.mem_sort, Finset.mem_filter] at hv₁
        exact layerBasis_entry_bound (hardNbr s) (md_LZ s) C k M hMb hv₁.2 pb hpb _
  have hb := md_rref_bound ((md_GU (hardNbr s) (md_LZ s) C k ⟨v, hvn⟩).take j) E
    (Nat.one_le_two_pow.trans hE1) (fun g hg => hGU g (List.mem_of_mem_take hg))
  have hsz := md_size_basis _ (isRref_rrefOf _) (md_Tb (s.g.n + 1) M) fun pb hpb i => by
    obtain ⟨h1, h2⟩ := hb pb hpb i
    exact ⟨lt_of_le_of_lt h1 (md_X_lt _ _), lt_of_le_of_lt h2 (md_X_lt _ _)⟩
  unfold md_Sd
  rw [cAdj_length]
  exact hsz

theorem md_headD_map {β : Type*} (g : ℕ → List β) : ∀ l : List ℕ, l ≠ [] →
    (l.map g).headD [] = g (l.headD 0)
  | _ :: _, _ => rfl

theorem md_headD_vlist {n : ℕ} {C : Finset (Fin n)} (hne : C.Nonempty) :
    (vlist C).headD 0 = (C.min' hne).val ∧ vlist C ≠ [] := by
  have hh := mg_vlist_head? hne
  cases hl : vlist C with
  | nil => rw [hl] at hh; simp at hh
  | cons _ _ =>
    rw [hl] at hh
    simp only [List.head?_cons, Option.some.injEq] at hh
    exact ⟨by rw [← hh]; rfl, List.cons_ne_nil _ _⟩

/-- **The machine computes `layerBasis` with the compressed lists.** -/
theorem md_fin_spec (s : Estimator.Setup) {C : Finset (Fin s.g.n)} (hne : C.Nonempty) :
    md_fin (cdata s) (vlist C) =
      (layerBasis (hardNbr s) (md_LZ s) C (C.card - 1) (C.min' hne)).map md_cv := by
  unfold md_fin
  rw [md_layers_eq _ _ _ _ _ fun k' _ v hv j => md_guard s C k' v hv j, mg_vlist_length]
  obtain ⟨h1, h2⟩ := md_headD_vlist hne
  rw [md_headD_map _ _ h2, h1]
  exact (md_lb_spec s (md_tokZ (cdata s)) (md_LZ s) (md_htokZ s) C (C.card - 1) _).2

/-! ## Correctness of the decision -/

/-- Renaming the colors by `md_phi` does not change list colorability. -/
theorem md_colorable_iff (s : Estimator.Setup) (C : Finset (Fin s.g.n))
    (hclos : ∀ v ∈ C, hardNbr s v ⊆ C) :
    (∃ y : Fin s.g.n → ℕ, (∀ v ∈ C, y v ∈ s.g.L v) ∧ ∀ v ∈ C, ∀ j ∈ hardNbr s v, y v ≠ y j) ↔
      ∃ y : Fin s.g.n → ℕ, (∀ v ∈ C, y v ∈ md_LZ s v) ∧
        ∀ v ∈ C, ∀ j ∈ hardNbr s v, y v ≠ y j := by
  constructor
  · rintro ⟨y, hyL, hyP⟩
    refine ⟨fun v => md_phi (cdata s) (y v), fun v hv => Finset.mem_image_of_mem _ (hyL v hv),
      fun v hv j hj h => ?_⟩
    have hjC := hclos v hv hj
    exact hyP v hv j hj (md_phi_inj _ (md_mem_F s (hyL v hv)) (md_mem_F s (hyL j hjC)) h)
  · rintro ⟨y, hyL, hyP⟩
    have hc : ∀ v ∈ C, ∃ c ∈ s.g.L v, md_phi (cdata s) c = y v :=
      fun v hv => Finset.mem_image.mp (hyL v hv)
    choose! c hcL hcy using hc
    refine ⟨c, hcL, fun v hv j hj h => hyP v hv j hj ?_⟩
    rw [← hcy v hv, ← hcy j (hclos v hv hj), h]

/-- **The decision criterion with compressed colors.** -/
theorem md_failed_iff (s : Estimator.Setup) (hvalid : s.g.valid) (hη0 : 0 < s.η)
    (hη1 : s.η < 1) {C : Finset (Fin s.g.n)} (hC : C ∈ components Finset.univ s.hardEdges)
    (hne : C.Nonempty) :
    C ∈ s.failed ↔ ∀ pb ∈ layerBasis (hardNbr s) (md_LZ s) C (C.card - 1) (C.min' hne),
      evalX (fun i => md_phi (cdata s) (greedyBlank s (C.min' hne) i)) (flatRow.symm pb.2) = 0 := by
  have hr : C.min' hne ∈ C := C.min'_mem hne
  have hCr : C = cls s (C.min' hne) := (cComps_rep s hC hne).1
  have hsym : ∀ i j, j ∈ hardNbr s i → i ∈ hardNbr s j := fun i j h =>
    mem_hardNbr.mpr (hard_adj_symm s (mem_hardNbr.mp h))
  have hclos : ∀ v ∈ C, hardNbr s v ⊆ C := fun v hv => hardNbr_subset_component s hC hv
  have hcard : ∀ v ∈ C, (hardNbr s v).card ≤ (md_LZ s v).card := fun v _ => by
    rw [md_LZ, Finset.card_image_of_injOn (md_injOn s v)]
    exact hardDeg_le_card s hvalid hη0 hη1 v
  have hX : OffProper (hardNbr s) (md_LZ s) C
      (fun i => md_phi (cdata s) (greedyBlank s (C.min' hne) i)) (C.min' hne) := by
    have hg := greedyBlank_offProper s hvalid hη0 hη1 (C.min' hne)
    rw [← hCr] at hg
    refine ⟨fun i hi hir => Finset.mem_image_of_mem _ (hg.1 i hi hir),
      fun i hi j hj hir hjr h => ?_⟩
    have hjC := hclos i hi hj
    exact hg.2 i hi j hj hir hjr
      (md_phi_inj _ (md_mem_F s (hg.1 i hi hir)) (md_mem_F s (hg.1 j hjC hjr)) h)
  have key := colorable_iff_layer hsym (notMem_hardNbr_self s) hcard hclos hr hX
  rw [← md_colorable_iff s C hclos, ← de_proper_nonempty_iff s hC] at key
  have hfail : C ∈ s.failed ↔ ¬ (s.proper C).Nonempty := by
    unfold Estimator.Setup.failed
    rw [Finset.mem_filter]
    exact ⟨fun h => h.2, fun h => ⟨hC, h⟩⟩
  rw [hfail, key]
  constructor
  · intro h pb hpb
    by_contra hne'
    exact h ⟨pb, hpb, hne'⟩
  · rintro h ⟨pb, hpb, hne'⟩
    exact hne' (h pb hpb)

theorem md_comp_nonempty (s : Estimator.Setup) {C : Finset (Fin s.g.n)}
    (hC : C ∈ components Finset.univ s.hardEdges) : C.Nonempty := by
  obtain ⟨i, hi⟩ := exists_cls_of_mem_components s hC
  exact ⟨i, hi ▸ mem_cls_self s i⟩

/-- **The machine decides whether a hard component has failed.** -/
theorem cFailedComp_spec (s : Estimator.Setup) (hvalid : s.g.valid) (hη0 : 0 < s.η)
    (hη1 : s.η < 1) {C : Finset (Fin s.g.n)} (hC : C ∈ components Finset.univ s.hardEdges) :
    cFailedComp (cdata s) (vlist C) = true ↔ C ∈ s.failed := by
  have hne := md_comp_nonempty s hC
  rw [md_failed_iff s hvalid hη0 hη1 hC hne]
  unfold cFailedComp
  rw [List.all_eq_true, md_fin_spec s hne, (md_headD_vlist hne).1, cGreedyBlank_spec,
    List.map_ofFn]
  constructor
  · intro h pb hpb
    have := h (md_cv pb) (List.mem_map_of_mem hpb)
    rw [decide_eq_true_eq] at this
    rw [← cEvalX_spec]
    exact this
  · intro h x hx
    obtain ⟨pb, hpb, rfl⟩ := List.mem_map.mp hx
    rw [decide_eq_true_eq]
    show cEvalX _ (List.ofFn pb.2) = 0
    rw [cEvalX_spec]
    exact h pb hpb

/-- **The failed components, as sorted vertex lists.** -/
theorem mem_cFailed (s : Estimator.Setup) (hvalid : s.g.valid) (hη0 : 0 < s.η) (hη1 : s.η < 1)
    (C : Finset (Fin s.g.n)) : vlist C ∈ cFailed (cdata s) ↔ C ∈ s.failed := by
  unfold cFailed
  rw [List.mem_filter, ← cComps_spec]
  constructor
  · rintro ⟨hC, h⟩
    exact (cFailedComp_spec s hvalid hη0 hη1 hC).mp h
  · intro h
    have hC : C ∈ components Finset.univ s.hardEdges := by
      unfold Estimator.Setup.failed at h
      exact (Finset.mem_filter.mp h).1
    exact ⟨hC, (cFailedComp_spec s hvalid hη0 hη1 hC).mpr h⟩

/-! ## Polynomial time of the machine -/

/-- The state of the machine: one basis per vertex of the component. -/
abbrev md_St := List (List (ℕ × List ℚ))

theorem md_foldG_size (S : ℕ) : ∀ (G : List (List ℚ)) (B : List (ℕ × List ℚ)),
    size (G.foldl (md_insG S) B) ≤ max (size B) S := by
  intro G
  induction G with
  | nil => intro B; exact le_max_left _ _
  | cons c G ih =>
    intro B
    rw [List.foldl_cons]
    refine (ih _).trans (max_le ?_ (le_max_right _ _))
    unfold md_insG
    split_ifs with h
    · exact h.trans (le_max_right _ _)
    · exact le_max_left _ _

theorem md_rrefG_size (S : ℕ) (G : List (List ℚ)) : size (md_rrefG S G) ≤ S + 1 := by
  have h := md_foldG_size S G []
  rw [md_size_nil] at h
  unfold md_rrefG
  omega

theorem md_size_mapG (C : List ℕ) (S : ℕ) (g : ℕ → List (List ℚ)) :
    size (C.map fun v => md_rrefG S (g v)) ≤ 1 + C.length * (2 * (S + 1) + 3) := by
  have h := md_size_list_le (C.map fun v => md_rrefG S (g v)) (S + 1) fun x hx => by
    obtain ⟨v, _, rfl⟩ := List.mem_map.mp hx
    exact md_rrefG_size S (g v)
  rwa [List.length_map] at h

theorem md_Tb_pb {I : Type*} {sz x y : I → ℕ} (hx : PB sz x) (hy : PB sz y) :
    PB sz (fun i => md_Tb (x i) (y i)) := by
  unfold md_Tb
  exact ((hx.mul hx).add ((((hx.mul hx).add ((hy.add (PB.const 1)).mul hx)).mul
    (hx.add (PB.const 1))).mul hx)).add (PB.const 1)

theorem md_S_pb {I : Type*} {sz x y : I → ℕ} (hx : PB sz x) (hy : PB sz y) :
    PB sz (fun i => md_S (x i) (y i)) := by
  unfold md_S
  exact (PB.const 1).add (hx.mul (((PB.const 2).mul ((((PB.const 2).mul
    (((PB.const 2).mul hx).add (PB.const 1))).add ((PB.const 1).add
    (hx.mul (((PB.const 8).mul hy).add (PB.const 9))))).add (PB.const 1))).add (PB.const 3)))

section MachinePT
variable {α : Type*} [Code α]

theorem md_PB_fst {β : Type*} [Code β] {S : α → ℕ} (hSb : PB (fun a => size a) S) :
    PB (fun p : α × β => size p) (fun p => S p.1) :=
  (hSb.comap (fun p : α × β => p.1)).trans (PB.of_le fun p => by rw [size_prod p]; omega)

theorem md_size_comp {β : Type*} [Code β] {g : α → β} (hg : PT g) :
    PT (fun a => size (g a)) :=
  (PT.len (PT.unary_size hg)).congr fun _ => Word.len_unary _

theorem md_row_comp {f : α → CData} {tok : α → ℕ → ℚ} {v : α → ℕ} (hf : PT f)
    (htok : PT (fun q : α × ℕ => tok q.1 q.2)) (hv : PT v) :
    PT (fun a => md_row (f a) (tok a) (v a)) := by
  have q1 : PT (fun q : α × ℕ => q.1) := PT.fst PT.id
  have q2 : PT (fun q : α × ℕ => q.2) := PT.snd PT.id
  have hif : PT (fun q : α × ℕ => if q.2 ∈ cHardNbr (f q.1) (v q.1) then (1 : ℚ) else 0) :=
    PT.ite (mg_dec_mem_nat q2 (mg_cHardNbr_comp (hf.comp q1) (hv.comp q1))) (PT.const 1)
      (PT.const 0)
  have hm := PT.map (xs := fun a => mg_V (f a))
    (f := fun (a : α) (i : ℕ) => if i ∈ cHardNbr (f a) (v a) then (1 : ℚ) else 0)
    (mg_V_comp hf) hif
  have hl : PT (fun a => (cLists (f a)).getD (v a) []) :=
    PT.listGetD (mg_cLists_comp hf) hv (PT.const [])
  have hs := PT.map (xs := fun a => (cLists (f a)).getD (v a) []) (f := tok) hl htok
  have hlast : PT (fun a => [-(((cLists (f a)).getD (v a) []).map (tok a)).sum]) :=
    PT.cons (PT.rat_neg (PT.ratSum hs)) (PT.const [])
  exact PT.append hm hlast

theorem md_sw_comp {i j : α → ℕ} {x : α → List ℚ} (hi : PT i) (hj : PT j) (hx : PT x) :
    PT (fun a => md_sw (i a) (j a) (x a)) :=
  PT.set (PT.set hx hi (PT.listGetD hx hj (PT.const 0))) hj (PT.listGetD hx hi (PT.const 0))

theorem md_idx_comp {C : α → List ℕ} {u : α → ℕ} (hC : PT C) (hu : PT u) :
    PT (fun a => md_idx (C a) (u a)) := by
  have hp : PT (fun q : α × ℕ => !decide (q.2 = u q.1)) :=
    PT.not (PT.dec_eq (PT.snd PT.id) (hu.comp (PT.fst PT.id)))
  have h := PT.takeWhile (xs := C) (p := fun (a : α) (x : ℕ) => !decide (x = u a)) hC hp
  exact PT.length h

theorem md_insG_comp {S : α → ℕ} {B : α → List (ℕ × List ℚ)} {c : α → List ℚ} (hS : PT S)
    (hB : PT B) (hc : PT c) : PT (fun a => md_insG (S a) (B a) (c a)) := by
  have hi := md_cRrefInsert_comp hB hc
  exact PT.ite (PT.dec_le (md_size_comp hi) hS) hi hB

theorem md_rrefG_comp {S : α → ℕ} {G : α → List (List ℚ)} (hS : PT S)
    (hSb : PB (fun a => size a) S) (hG : PT G) : PT (fun a => md_rrefG (S a) (G a)) := by
  have hf : PT (fun p : α × List (ℕ × List ℚ) × List ℚ => md_insG (S p.1) p.2.1 p.2.2) :=
    md_insG_comp (hS.comp (PT.fst PT.id)) (PT.fst (PT.snd PT.id)) (PT.snd (PT.snd PT.id))
  obtain ⟨B, hB⟩ := hSb.add (PB.const 1)
  have h := PT.foldl (xs := G) (s₀ := fun _ => ([] : List (ℕ × List ℚ)))
    (f := fun a B c => md_insG (S a) B c) hG (PT.const []) hf
    ⟨B, fun a l _ => by
      show size (l.foldl (md_insG (S a)) []) ≤ _
      have h1 := md_foldG_size (S a) l []
      rw [md_size_nil] at h1
      have h2 := hB a
      beta_reduce at h2
      omega⟩
  exact h

theorem md_gens_comp {f : α → CData} {tok : α → ℕ → ℚ} {C : α → List ℕ} {st : α → md_St}
    {v : α → ℕ} (hf : PT f) (htok : PT (fun q : α × ℕ => tok q.1 q.2)) (hC : PT C)
    (hst : PT st) (hv : PT v) : PT (fun a => md_gens (f a) (tok a) (C a) (st a) (v a)) := by
  have q1 : PT (fun q : α × ℕ => q.1) := PT.fst PT.id
  have q2 : PT (fun q : α × ℕ => q.2) := PT.snd PT.id
  have hfilt := PT.filter (xs := fun a => cHardNbr (f a) (v a))
    (p := fun (a : α) (u : ℕ) => decide (u ∈ C a)) (mg_cHardNbr_comp hf hv)
    (mg_dec_mem_nat q2 (hC.comp q1))
  have hget : PT (fun q : α × ℕ => (st q.1).getD (md_idx (C q.1) q.2) []) :=
    PT.listGetD (hst.comp q1) (md_idx_comp (hC.comp q1) q2) (PT.const [])
  have r11 : PT (fun r : (α × ℕ) × (ℕ × List ℚ) => r.1.1) := PT.fst (PT.fst PT.id)
  have r12 : PT (fun r : (α × ℕ) × (ℕ × List ℚ) => r.1.2) := PT.snd (PT.fst PT.id)
  have r22 : PT (fun r : (α × ℕ) × (ℕ × List ℚ) => r.2.2) := PT.snd (PT.snd PT.id)
  have hin := PT.map (xs := fun q : α × ℕ => (st q.1).getD (md_idx (C q.1) q.2) [])
    (f := fun (q : α × ℕ) (pb : ℕ × List ℚ) => md_sw (v q.1) q.2 pb.2) hget
    (md_sw_comp (hv.comp r11) r12 r22)
  have hfm := PT.flatMap (xs := fun a => (cHardNbr (f a) (v a)).filter fun u => decide (u ∈ C a))
    (f := fun (a : α) (u : ℕ) => ((st a).getD (md_idx (C a) u) []).map
      fun (pb : ℕ × List ℚ) => md_sw (v a) u pb.2) hfilt hin
  exact PT.cons (md_row_comp hf htok hv) hfm

theorem md_lstep_comp {f : α → CData} {tok : α → ℕ → ℚ} {S : α → ℕ} {C : α → List ℕ}
    (hf : PT f) (htok : PT (fun q : α × ℕ => tok q.1 q.2)) (hS : PT S)
    (hSb : PB (fun a => size a) S) (hC : PT C) :
    PT (fun q : α × md_St => md_lstep (f q.1) (tok q.1) (S q.1) (C q.1) q.2) := by
  have p1 : PT (fun q : α × md_St => q.1) := PT.fst PT.id
  have r11 : PT (fun r : (α × md_St) × ℕ => r.1.1) := PT.fst (PT.fst PT.id)
  have r12 : PT (fun r : (α × md_St) × ℕ => r.1.2) := PT.snd (PT.fst PT.id)
  have r2 : PT (fun r : (α × md_St) × ℕ => r.2) := PT.snd PT.id
  have htok' : PT (fun q : ((α × md_St) × ℕ) × ℕ => tok q.1.1.1 q.2) :=
    htok.comp (PT.prodMk (PT.fst (PT.fst (PT.fst PT.id))) (PT.snd PT.id))
  have hgens := md_gens_comp (f := fun r : (α × md_St) × ℕ => f r.1.1)
    (tok := fun r => tok r.1.1) (C := fun r => C r.1.1) (st := fun r => r.1.2)
    (v := fun r => r.2) (hf.comp r11) htok' (hC.comp r11) r12 r2
  have hSb' : PB (fun r : (α × md_St) × ℕ => size r) (fun r => S r.1.1) :=
    md_PB_fst (md_PB_fst hSb)
  have hin := md_rrefG_comp (S := fun r : (α × md_St) × ℕ => S r.1.1) (hS.comp r11) hSb' hgens
  have hm := PT.map (xs := fun q : α × md_St => C q.1)
    (f := fun (q : α × md_St) (v : ℕ) => md_rrefG (S q.1) (md_gens (f q.1) (tok q.1) (C q.1) q.2 v))
    (hC.comp p1) hin
  exact hm

theorem md_layers_comp {f : α → CData} {tok : α → ℕ → ℚ} {S : α → ℕ} {C : α → List ℕ}
    (hf : PT f) (htok : PT (fun q : α × ℕ => tok q.1 q.2)) (hS : PT S)
    (hSb : PB (fun a => size a) S) (hC : PT C) :
    PT (fun a => md_layers (f a) (tok a) (S a) (C a) ((C a).length - 1)) := by
  have hc : PT (fun a => Word.unary ((C a).length - 1)) :=
    PT.unary (PT.sub (PT.length hC) (PT.const 1)) (PT.unary_size hC) fun a => by
      rw [Word.len_unary]
      have := length_le_size (C a)
      omega
  have q1 : PT (fun q : α × ℕ => q.1) := PT.fst PT.id
  have q2 : PT (fun q : α × ℕ => q.2) := PT.snd PT.id
  have htok' : PT (fun r : (α × ℕ) × ℕ => tok r.1.1 r.2) :=
    htok.comp (PT.prodMk (PT.fst (PT.fst PT.id)) (PT.snd PT.id))
  have hrow : PT (fun q : α × ℕ => [md_row (f q.1) (tok q.1) q.2]) :=
    PT.cons (md_row_comp (hf.comp q1) htok' q2) (PT.const [])
  have h0 := PT.map (xs := C) (f := fun (a : α) (v : ℕ) => md_rrefG (S a) [md_row (f a) (tok a) v])
    hC (md_rrefG_comp (S := fun q : α × ℕ => S q.1) (hS.comp q1) (md_PB_fst hSb) hrow)
  have hstep := md_lstep_comp hf htok hS hSb hC
  obtain ⟨B, hB⟩ := (PB.const 1).add (hC.size_le.mul
    (((PB.const 2).mul (hSb.add (PB.const 1))).add (PB.const 3)))
  have hit := PT.iterate (c := fun a => Word.unary ((C a).length - 1))
    (s₀ := fun a => md_linit (f a) (tok a) (S a) (C a))
    (f := fun a st => md_lstep (f a) (tok a) (S a) (C a) st) hc h0 hstep ⟨B, fun a k _ => by
      show size ((md_lstep (f a) (tok a) (S a) (C a))^[k] (md_linit (f a) (tok a) (S a) (C a))) ≤ _
      have h1 : size ((md_lstep (f a) (tok a) (S a) (C a))^[k]
          (md_linit (f a) (tok a) (S a) (C a))) ≤ 1 + (C a).length * (2 * (S a + 1) + 3) := by
        cases k with
        | zero =>
          show size (md_linit (f a) (tok a) (S a) (C a)) ≤ _
          unfold md_linit
          exact md_size_mapG _ _ _
        | succ k =>
          rw [Function.iterate_succ_apply']
          unfold md_lstep
          exact md_size_mapG _ _ _
      have h2 := length_le_size (C a)
      have h3 := hB a
      beta_reduce at h3
      have h4 : (C a).length * (2 * (S a + 1) + 3) ≤ size (C a) * (2 * (S a + 1) + 3) :=
        Nat.mul_le_mul_right _ h2
      omega⟩
  refine hit.congr fun a => ?_
  rw [Word.len_unary]
  rfl

theorem md_F_comp {f : α → CData} (hf : PT f) : PT (fun a => md_F (f a)) :=
  PT.flatten (mg_cLists_comp hf)

theorem md_phi_comp {f : α → CData} {c : α → ℕ} (hf : PT f) (hc : PT c) :
    PT (fun a => md_phi (f a) (c a)) := by
  have hp : PT (fun q : α × ℕ => !decide (q.2 = c q.1)) :=
    PT.not (PT.dec_eq (PT.snd PT.id) (hc.comp (PT.fst PT.id)))
  have h := PT.takeWhile (xs := fun a => md_F (f a))
    (p := fun (a : α) (x : ℕ) => !decide (x = c a)) (md_F_comp hf) hp
  exact PT.length h

theorem md_wordF_comp {f : α → CData} (hf : PT f) :
    PT (fun a => Word.unary (md_F (f a)).length) :=
  PT.unary (PT.length (md_F_comp hf)) (PT.unary_size (md_F_comp hf)) fun a => by
    rw [Word.len_unary]
    exact length_le_size _

theorem md_tokZ_comp {f : α → CData} {c : α → ℕ} (hf : PT f) (hc : PT c) :
    PT (fun a => md_tokZ (f a) (c a)) :=
  PT.rat_pow (x := fun _ => (2 : ℚ)) (PT.const 2) (md_phi_comp hf hc) (md_wordF_comp hf)
    fun a => by
      rw [Word.len_unary]
      exact md_phi_le _ _

theorem md_Tb_comp {x y : α → ℕ} (hx : PT x) (hy : PT y) : PT (fun a => md_Tb (x a) (y a)) := by
  unfold md_Tb
  fun_prop

theorem md_S_comp {x y : α → ℕ} (hx : PT x) (hy : PT y) : PT (fun a => md_S (x a) (y a)) := by
  unfold md_S
  fun_prop

theorem md_Sd_comp {f : α → CData} (hf : PT f) : PT (fun a => md_Sd (f a)) := by
  have hA : PT (fun a => (cAdj (f a)).length + 1) := PT.add (PT.length (mg_cAdj_comp hf)) (PT.const 1)
  have hM : PT (fun a => (md_F (f a)).length) := PT.length (md_F_comp hf)
  exact md_S_comp hA (md_Tb_comp hA hM)

theorem md_Sd_pb {f : α → CData} (hf : PT f) : PB (fun a => size a) (fun a => md_Sd (f a)) := by
  have hA : PB (fun a => size a) (fun a => (cAdj (f a)).length + 1) :=
    ((mg_cAdj_comp hf).size_le.add (PB.const 1)).mono fun a => by
      have := length_le_size (cAdj (f a))
      omega
  have hM : PB (fun a => size a) (fun a => (md_F (f a)).length) :=
    (md_F_comp hf).size_le.mono fun a => length_le_size _
  exact md_S_pb hA (md_Tb_pb hA hM)

end MachinePT

theorem md_fin_pt : PT (fun p : CData × List ℕ => md_fin p.1 p.2) := by
  have p1 : PT (fun p : CData × List ℕ => p.1) := PT.fst PT.id
  have p2 : PT (fun p : CData × List ℕ => p.2) := PT.snd PT.id
  have htok : PT (fun q : (CData × List ℕ) × ℕ => md_tokZ q.1.1 q.2) :=
    md_tokZ_comp (PT.fst (PT.fst PT.id)) (PT.snd PT.id)
  have hl := md_layers_comp (f := fun p : CData × List ℕ => p.1) (tok := fun p => md_tokZ p.1)
    (S := fun p => md_Sd p.1) (C := fun p => p.2) p1 htok (md_Sd_comp p1) (md_Sd_pb p1) p2
  exact (PT.getD (PT.head? hl) (PT.const [])).congr fun p => List.headD_eq_head?_getD.symm

/-- **The decision for one component is polynomial time** (on all inputs). -/
theorem cFailedComp_pt : PT (fun p : CData × List ℕ => cFailedComp p.1 p.2) := by
  have p1 : PT (fun p : CData × List ℕ => p.1) := PT.fst PT.id
  have p2 : PT (fun p : CData × List ℕ => p.2) := PT.snd PT.id
  have hr : PT (fun p : CData × List ℕ => p.2.headD 0) :=
    (PT.getD (PT.head? p2) (PT.const 0)).congr fun p => List.headD_eq_head?_getD.symm
  have hg : PT (fun p : CData × List ℕ => cGreedyBlank p.1 (p.2.headD 0)) :=
    PT.comp (f := fun p : CData × ℕ => cGreedyBlank p.1 p.2)
      (g := fun p : CData × List ℕ => (p.1, p.2.headD 0)) cGreedyBlank_pt (PT.prodMk p1 hr)
  have hX : PT (fun p : CData × List ℕ => (cGreedyBlank p.1 (p.2.headD 0)).map (md_phi p.1)) :=
    PT.map (xs := fun p : CData × List ℕ => cGreedyBlank p.1 (p.2.headD 0))
      (f := fun (p : CData × List ℕ) (c : ℕ) => md_phi p.1 c) hg
      (md_phi_comp (PT.fst (PT.fst PT.id)) (PT.snd PT.id))
  have q1 : PT (fun q : (CData × List ℕ) × (ℕ × List ℚ) => q.1) := PT.fst PT.id
  have hev := cEvalX_pt
    (X := fun q : (CData × List ℕ) × (ℕ × List ℚ) =>
      (cGreedyBlank q.1.1 (q.1.2.headD 0)).map (md_phi q.1.1))
    (p := fun q => q.2.2) (w := fun q => Word.unary (md_F q.1.1).length)
    (PT.comp (f := fun p : CData × List ℕ => (cGreedyBlank p.1 (p.2.headD 0)).map (md_phi p.1))
      (g := fun q : (CData × List ℕ) × (ℕ × List ℚ) => q.1) hX q1)
    (PT.snd (PT.snd PT.id)) (md_wordF_comp (PT.fst q1)) fun q x hx => by
      obtain ⟨c, _, rfl⟩ := List.mem_map.mp hx
      rw [Word.len_unary]
      exact md_phi_le _ _
  have hdec := PT.rat_dec_eq hev (PT.const 0)
  have hall := PT.all (xs := fun p : CData × List ℕ => md_fin p.1 p.2)
    (p := fun (p : CData × List ℕ) (pb : ℕ × List ℚ) =>
      decide (cEvalX ((cGreedyBlank p.1 (p.2.headD 0)).map (md_phi p.1)) pb.2 = 0))
    md_fin_pt hdec
  exact hall

/-- **The failed components are computed in polynomial time.** -/
theorem cFailed_pt : PT (fun d : CData => cFailed d) :=
  PT.filter (xs := fun d => cComps d) (p := fun d C => cFailedComp d C) cComps_pt cFailedComp_pt

section CompPT
variable {α : Type*} [Code α]

@[fun_prop] theorem md_cFailedComp_comp {f : α → CData} {C : α → List ℕ} (hf : PT f)
    (hC : PT C) : PT (fun a => cFailedComp (f a) (C a)) :=
  PT.comp (f := fun p : CData × List ℕ => cFailedComp p.1 p.2) (g := fun a => (f a, C a))
    cFailedComp_pt (PT.prodMk hf hC)

@[fun_prop] theorem md_cFailed_comp {f : α → CData} (hf : PT f) : PT (fun a => cFailed (f a)) :=
  PT.comp (f := fun d : CData => cFailed d) (g := f) cFailed_pt hf

@[fun_prop] theorem md_cGreedyBlank_comp {f : α → CData} {r : α → ℕ} (hf : PT f) (hr : PT r) :
    PT (fun a => cGreedyBlank (f a) (r a)) :=
  PT.comp (f := fun p : CData × ℕ => cGreedyBlank p.1 p.2) (g := fun a => (f a, r a))
    cGreedyBlank_pt (PT.prodMk hf hr)

end CompPT

end Forest.Est
