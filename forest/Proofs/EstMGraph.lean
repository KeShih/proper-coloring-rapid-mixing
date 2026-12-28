import Proofs.EstParse
import Proofs.EstOrder

/-!
# Est: the hard graph on the parsed data, computed by one fixed program

The estimator program first reads its input into `CData` (`Proofs/EstParse.lean`).  This
file computes, as functions of `d : CData` that are polynomial time (`PT`), the graph data
of §11 and identifies them with the specification on `cdata s`:

* the active edges `cActive` (pairs `i < j` of adjacent vertices, lexicographically) and the
  edge factors `cBetaAt`, the threshold `cTheta = θ`;
* the hard edges `cHard`, the hard neighbourhoods `cHardNbr`;
* breadth-first search from a vertex: the hard class `cCls` and the levels `cLvl`;
* the order `cHardOrder` of Lemma 11.2 (equal to `hardOrder` of `Proofs/EstOrder.lean`);
* the hard components `cComps`, one sorted list per component.

Vertices are natural numbers, vertex sets sorted duplicate-free lists; `vlist S` is the
sorted list of values of `S : Finset (Fin n)`.  All loops run over
`List.range (cAdj d).length` (the length of the adjacency matrix), never over the binary
number `cN d`, so that the functions are polynomial time on every `d`.
-/

set_option autoImplicit false
noncomputable section
open scoped Classical
namespace Forest.Est
open Forest Forest.Estimator Forest.BitLib

/-! ## The parsed data -/

/-- Parsed estimator data: ((n, adjacency rows), sorted lists, edge factors on i<j), η, δ. -/
abbrev CData := ((ℕ × List (List Bool)) × List (List ℕ) × List (List (Option ℚ))) × ℚ × ℚ

def cdata (s : Estimator.Setup) : CData := (BitLib.parseCount s.g, s.η, s.δ)

/-- The parsed data are computed from the input of the estimator. -/
theorem mg_cdata_pt : PT (fun a : EstIn => cdata ⟨a.g, a.η, a.δ⟩) := PT.parseEst

def cN (d : CData) : ℕ := d.1.1.1
def cAdj (d : CData) : List (List Bool) := d.1.1.2
def cLists (d : CData) : List (List ℕ) := d.1.2.1
def cBeta (d : CData) : List (List (Option ℚ)) := d.1.2.2
def cEta (d : CData) : ℚ := d.2.1
def cDelta (d : CData) : ℚ := d.2.2

section Proj
variable (s : Estimator.Setup)
@[simp] theorem cN_cdata : cN (cdata s) = s.g.n := rfl
@[simp] theorem cAdj_cdata : cAdj (cdata s) = adjacency s.g.graph := rfl
@[simp] theorem cLists_cdata : cLists (cdata s) = parsedLists s.g := rfl
@[simp] theorem cBeta_cdata : cBeta (cdata s) = parsedBeta s.g := rfl
@[simp] theorem cEta_cdata : cEta (cdata s) = s.η := rfl
@[simp] theorem cDelta_cdata : cDelta (cdata s) = s.δ := rfl
theorem cAdj_length : (cAdj (cdata s)).length = s.g.n := adjacency_length _
end Proj

section ProjPT
variable {α : Type*} [Code α] {f : α → CData}
@[fun_prop] theorem mg_cN_comp (h : PT f) : PT (fun a => cN (f a)) := by unfold cN; fun_prop
@[fun_prop] theorem mg_cAdj_comp (h : PT f) : PT (fun a => cAdj (f a)) := by unfold cAdj; fun_prop
@[fun_prop] theorem mg_cLists_comp (h : PT f) : PT (fun a => cLists (f a)) := by
  unfold cLists; fun_prop
@[fun_prop] theorem mg_cBeta_comp (h : PT f) : PT (fun a => cBeta (f a)) := by
  unfold cBeta; fun_prop
@[fun_prop] theorem mg_cEta_comp (h : PT f) : PT (fun a => cEta (f a)) := by unfold cEta; fun_prop
@[fun_prop] theorem mg_cDelta_comp (h : PT f) : PT (fun a => cDelta (f a)) := by
  unfold cDelta; fun_prop
end ProjPT

theorem cN_pt : PT (fun d : CData => cN d) := mg_cN_comp PT.id
theorem cAdj_pt : PT (fun d : CData => cAdj d) := mg_cAdj_comp PT.id
theorem cLists_pt : PT (fun d : CData => cLists d) := mg_cLists_comp PT.id
theorem cBeta_pt : PT (fun d : CData => cBeta d) := mg_cBeta_comp PT.id
theorem cEta_pt : PT (fun d : CData => cEta d) := mg_cEta_comp PT.id
theorem cDelta_pt : PT (fun d : CData => cDelta d) := mg_cDelta_comp PT.id

/-! ## Sorted vertex lists -/

/-- The sorted list of values of a vertex set. -/
def vlist {n : ℕ} (S : Finset (Fin n)) : List ℕ := (S.sort (· ≤ ·)).map Fin.val

theorem mg_mem_vlist {n : ℕ} {S : Finset (Fin n)} {x : ℕ} :
    x ∈ vlist S ↔ ∃ h : x < n, (⟨x, h⟩ : Fin n) ∈ S := by
  unfold vlist
  rw [List.mem_map]
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨y.2, (Finset.mem_sort _).mp hy⟩
  · rintro ⟨h, hx⟩
    exact ⟨⟨x, h⟩, (Finset.mem_sort _).mpr hx, rfl⟩

theorem mg_mem_vlist_val {n : ℕ} {S : Finset (Fin n)} {v : Fin n} : v.val ∈ vlist S ↔ v ∈ S := by
  rw [mg_mem_vlist]
  exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨v.2, h⟩⟩

theorem mg_vlist_pairwise {n : ℕ} (S : Finset (Fin n)) : (vlist S).Pairwise (· < ·) := by
  unfold vlist
  rw [List.pairwise_map]
  exact (List.sortedLT_iff_pairwise.mp (Finset.sortedLT_sort S)).imp fun h => h

theorem mg_eq_of_pairwise {l₁ l₂ : List ℕ} (h₁ : l₁.Pairwise (· < ·)) (h₂ : l₂.Pairwise (· < ·))
    (h : ∀ x, x ∈ l₁ ↔ x ∈ l₂) : l₁ = l₂ :=
  List.Pairwise.eq_of_mem_iff h₁ h₂ h

/-- A strictly increasing list with the members of `S` is `vlist S`. -/
theorem mg_eq_vlist {n : ℕ} {S : Finset (Fin n)} {l : List ℕ} (hl : l.Pairwise (· < ·))
    (h : ∀ x, x ∈ l ↔ ∃ hx : x < n, (⟨x, hx⟩ : Fin n) ∈ S) : l = vlist S :=
  mg_eq_of_pairwise hl (mg_vlist_pairwise S) fun x => (h x).trans mg_mem_vlist.symm

theorem mg_vlist_injective {n : ℕ} {S T : Finset (Fin n)} (h : vlist S = vlist T) : S = T := by
  ext v
  rw [← mg_mem_vlist_val, ← mg_mem_vlist_val, h]

theorem mg_vlist_singleton {n : ℕ} (v : Fin n) : vlist ({v} : Finset (Fin n)) = [v.val] := by
  unfold vlist
  rw [Finset.sort_singleton]
  rfl

theorem mg_vlist_length {n : ℕ} (S : Finset (Fin n)) : (vlist S).length = S.card := by
  unfold vlist
  rw [List.length_map, Finset.length_sort]

/-- The representative `min'` heads the list. -/
theorem mg_vlist_head? {n : ℕ} {S : Finset (Fin n)} (h : S.Nonempty) :
    (vlist S).head? = some (S.min' h).val := by
  have hmem : (S.min' h).val ∈ vlist S := mg_mem_vlist_val.mpr (S.min'_mem h)
  have hp := mg_vlist_pairwise S
  cases hl : vlist S with
  | nil => rw [hl] at hmem; simp at hmem
  | cons a t =>
    rw [hl] at hmem hp
    have ha : a ∈ vlist S := by rw [hl]; exact List.mem_cons_self
    obtain ⟨hax, haS⟩ := mg_mem_vlist.mp ha
    have h1 : S.min' h ≤ ⟨a, hax⟩ := S.min'_le _ haS
    have h2 : a ≤ (S.min' h).val := by
      rcases List.mem_cons.mp hmem with e | e
      · exact e ▸ le_rfl
      · exact le_of_lt (List.rel_of_pairwise_cons hp e)
    have h3 : (S.min' h).val ≤ a := h1
    simp only [List.head?_cons, Option.some.injEq]
    omega

/-! ## The adjacency matrix and the active edges -/

/-- The vertices `0, …, n-1`, with `n` the number of adjacency rows. -/
def mg_V (d : CData) : List ℕ := List.range (cAdj d).length

/-- An entry of the adjacency matrix, `false` off the matrix. -/
def mg_adj (d : CData) (i j : ℕ) : Bool := ((cAdj d).getD i []).getD j false

/-- The active edges: pairs `i < j` with `adj[i][j]`, in lexicographic order. -/
def cActive (d : CData) : List (ℕ × ℕ) :=
  (mg_V d).flatMap fun i =>
    ((mg_V d).filter fun j => decide (i < j) && mg_adj d i j).map fun j => (i, j)

theorem mg_V_cdata (s : Estimator.Setup) : mg_V (cdata s) = List.range s.g.n := by
  unfold mg_V; rw [cAdj_length]

theorem mg_mem_V {d : CData} {i : ℕ} : i ∈ mg_V d ↔ i < (cAdj d).length := List.mem_range

theorem mg_V_pairwise (d : CData) : (mg_V d).Pairwise (· < ·) := List.pairwise_lt_range

theorem mg_adj_cdata (s : Estimator.Setup) (i j : Fin s.g.n) :
    mg_adj (cdata s) i.val j.val = decide (s.g.graph.Adj i j) := by
  unfold mg_adj
  rw [cAdj_cdata, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD]
  exact getElem?_adjacency s.g.graph i j

theorem mg_mem_cActive_iff (d : CData) (i j : ℕ) :
    (i, j) ∈ cActive d ↔ i < j ∧ j < (cAdj d).length ∧ mg_adj d i j = true := by
  unfold cActive
  simp only [List.mem_flatMap, List.mem_map, List.mem_filter, mg_mem_V, Bool.and_eq_true,
    decide_eq_true_eq, Prod.mk.injEq]
  constructor
  · rintro ⟨a, _, b, ⟨hb, hab, hadj⟩, rfl, rfl⟩
    exact ⟨hab, hb, hadj⟩
  · rintro ⟨hij, hj, hadj⟩
    exact ⟨i, by omega, j, ⟨hj, hij, hadj⟩, rfl, rfl⟩

theorem mem_cActive (s : Estimator.Setup) (i j : ℕ) :
    (i, j) ∈ cActive (cdata s) ↔
      ∃ (hi : i < s.g.n) (hj : j < s.g.n), (⟨i, hi⟩, ⟨j, hj⟩) ∈ s.g.activeEdges := by
  rw [mg_mem_cActive_iff, cAdj_length]
  unfold CountInput.activeEdges edges
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨hij, hj, hadj⟩
    have hi : i < s.g.n := by omega
    refine ⟨hi, hj, hij, ?_⟩
    have h := mg_adj_cdata s ⟨i, hi⟩ ⟨j, hj⟩
    rw [hadj] at h
    exact of_decide_eq_true h.symm
  · rintro ⟨hi, hj, hij, hadj⟩
    refine ⟨hij, hj, ?_⟩
    have h := mg_adj_cdata s ⟨i, hi⟩ ⟨j, hj⟩
    rw [h]
    exact decide_eq_true hadj

theorem cActive_nodup (d : CData) : (cActive d).Nodup := by
  unfold cActive
  rw [List.nodup_flatMap]
  refine ⟨fun i _ => ?_, ?_⟩
  · refine List.Nodup.map (fun a b h => (Prod.mk.inj h).2) ?_
    exact (List.nodup_range).filter _
  · refine (mg_V_pairwise d).imp fun {a b} hab => ?_
    intro x hxa hxb
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hxa
    obtain ⟨_, _, he⟩ := List.mem_map.mp hxb
    have := (Prod.mk.inj he).1
    omega

/-- The active edges are listed in strictly increasing lexicographic order. -/
theorem cActive_sorted (d : CData) :
    (cActive d).Pairwise fun e f => e.1 < f.1 ∨ (e.1 = f.1 ∧ e.2 < f.2) := by
  unfold cActive
  rw [List.pairwise_flatMap]
  refine ⟨fun i _ => ?_, ?_⟩
  · rw [List.pairwise_map]
    exact ((mg_V_pairwise d).filter _).imp fun h => Or.inr ⟨rfl, h⟩
  · refine (mg_V_pairwise d).imp fun {a b} hab => ?_
    intro x hx y hy
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hy
    exact Or.inl hab

theorem cActive_length (s : Estimator.Setup) :
    (cActive (cdata s)).length = s.g.activeEdges.card := by
  let φ : Fin s.g.n × Fin s.g.n → ℕ × ℕ := fun e => (e.1.val, e.2.val)
  have hφ : Function.Injective φ := by
    rintro ⟨a, b⟩ ⟨c, d⟩ h
    simp only [φ, Prod.mk.injEq] at h
    rw [Fin.ext h.1, Fin.ext h.2]
  have hset : (cActive (cdata s)).toFinset = s.g.activeEdges.image φ := by
    ext ⟨i, j⟩
    rw [List.mem_toFinset, mem_cActive, Finset.mem_image]
    constructor
    · rintro ⟨hi, hj, he⟩
      exact ⟨_, he, rfl⟩
    · rintro ⟨⟨a, b⟩, he, hab⟩
      simp only [φ, Prod.mk.injEq] at hab
      obtain ⟨rfl, rfl⟩ := hab
      exact ⟨a.2, b.2, he⟩
  rw [← List.toFinset_card_of_nodup (cActive_nodup _), hset,
    Finset.card_image_of_injective _ hφ]

/-! ## Edge factors and the threshold -/

/-- The parsed factor of the ordered pair `(min i j, max i j)`, `0` if absent. -/
def cBetaAt (d : CData) (i j : ℕ) : ℚ :=
  (((cBeta d).getD (min i j) []).getD (max i j) none).getD 0

theorem mg_cBetaAt_comm (d : CData) (i j : ℕ) : cBetaAt d i j = cBetaAt d j i := by
  unfold cBetaAt; rw [min_comm, max_comm]

theorem cBetaAt_spec (s : Estimator.Setup) {i j : ℕ} (hi : i < s.g.n) (hj : j < s.g.n)
    (h : (⟨i, hi⟩, ⟨j, hj⟩) ∈ s.g.activeEdges) :
    cBetaAt (cdata s) i j = s.g.β ⟨i, hi⟩ ⟨j, hj⟩ := by
  unfold CountInput.activeEdges edges at h
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h
  have hij : i < j := h.1
  unfold cBetaAt
  rw [min_eq_left hij.le, max_eq_right hij.le, cBeta_cdata, List.getD_eq_getElem?_getD,
    List.getD_eq_getElem?_getD]
  have e := getElem?_parsedBeta s.g ⟨i, hi⟩ ⟨j, hj⟩
  simp only at e
  rw [e, if_pos h]
  rfl

/-- The threshold `θ`. -/
def cTheta (d : CData) : ℚ :=
  cEta d / (64 * ((cN d : ℚ) + 1) * (((cActive d).length : ℚ) + 1))

theorem cTheta_spec (s : Estimator.Setup) : cTheta (cdata s) = s.θ := by
  unfold cTheta Estimator.Setup.θ
  rw [cActive_length, cEta_cdata, cN_cdata]

/-! ## Hard edges and hard neighbourhoods -/

/-- The hard edges: active pairs with factor below `θ`. -/
def cHard (d : CData) : List (ℕ × ℕ) :=
  (cActive d).filter fun e => decide (cBetaAt d e.1 e.2 < cTheta d)

theorem mem_cHard (s : Estimator.Setup) (i j : ℕ) :
    (i, j) ∈ cHard (cdata s) ↔
      ∃ (hi : i < s.g.n) (hj : j < s.g.n), (⟨i, hi⟩, ⟨j, hj⟩) ∈ s.hardEdges := by
  unfold cHard Estimator.Setup.hardEdges
  rw [List.mem_filter, mem_cActive, cTheta_spec]
  simp only [Finset.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨hi, hj, he⟩, hlt⟩
    exact ⟨hi, hj, he, by rwa [cBetaAt_spec s hi hj he] at hlt⟩
  · rintro ⟨hi, hj, he, hlt⟩
    exact ⟨⟨hi, hj, he⟩, by rwa [cBetaAt_spec s hi hj he]⟩

theorem mg_cHard_nodup (d : CData) : (cHard d).Nodup := (cActive_nodup d).filter _

theorem mg_cHard_sorted (d : CData) :
    (cHard d).Pairwise fun e f => e.1 < f.1 ∨ (e.1 = f.1 ∧ e.2 < f.2) :=
  (cActive_sorted d).filter _

theorem mg_hard_iff (s : Estimator.Setup) (u v : Fin s.g.n) :
    (decide ((u.val, v.val) ∈ cHard (cdata s)) || decide ((v.val, u.val) ∈ cHard (cdata s)))
      = true ↔ adjacent s.hardEdges u v := by
  simp only [Bool.or_eq_true, decide_eq_true_eq, mem_cHard]
  unfold adjacent
  constructor
  · rintro (⟨_, _, h⟩ | ⟨_, _, h⟩)
    · exact Or.inl h
    · exact Or.inr h
  · rintro (h | h)
    · exact Or.inl ⟨u.2, v.2, h⟩
    · exact Or.inr ⟨v.2, u.2, h⟩

/-- The sorted hard neighbours of `v`. -/
def cHardNbr (d : CData) (v : ℕ) : List ℕ :=
  (mg_V d).filter fun u => decide ((v, u) ∈ cHard d) || decide ((u, v) ∈ cHard d)

theorem cHardNbr_spec (s : Estimator.Setup) (v : Fin s.g.n) :
    cHardNbr (cdata s) v.val = vlist (hardNbr s v) := by
  refine mg_eq_vlist ((mg_V_pairwise _).filter _) fun x => ?_
  unfold cHardNbr
  rw [List.mem_filter, mg_mem_V, cAdj_length]
  constructor
  · rintro ⟨hx, h⟩
    exact ⟨hx, mem_hardNbr.mpr ((mg_hard_iff s v ⟨x, hx⟩).mp h)⟩
  · rintro ⟨hx, h⟩
    exact ⟨hx, (mg_hard_iff s v ⟨x, hx⟩).mpr (mem_hardNbr.mp h)⟩

/-! ## Polynomial time: active edges, factors, hard edges

All statements are first proved for compositions with an arbitrary `PT` map `f : α → CData`
(these are registered with `fun_prop`), and then specialized to `f = id`. -/

section GraphPT
variable {α : Type*} [Code α]

/-- Membership of a natural number in a list is tested in polynomial time. -/
theorem mg_dec_mem_nat {x : α → ℕ} {xs : α → List ℕ} (hx : PT x) (h : PT xs) :
    PT (fun a => decide (x a ∈ xs a)) :=
  (PT.dec_mem Faithful.nat hx h).congr fun _ => decide_eq_decide.2 Iff.rfl

/-- Membership of a pair of natural numbers in a list is tested in polynomial time. -/
theorem mg_dec_mem_pair {x : α → ℕ × ℕ} {xs : α → List (ℕ × ℕ)} (hx : PT x) (h : PT xs) :
    PT (fun a => decide (x a ∈ xs a)) :=
  (PT.dec_mem (Faithful.pair Faithful.nat Faithful.nat) hx h).congr fun _ =>
    decide_eq_decide.2 Iff.rfl

@[fun_prop] theorem mg_V_comp {f : α → CData} (h : PT f) : PT (fun a => mg_V (f a)) := by
  unfold mg_V; fun_prop

@[fun_prop] theorem mg_adj_comp {f : α → CData} {i j : α → ℕ} (h : PT f) (hi : PT i)
    (hj : PT j) : PT (fun a => mg_adj (f a) (i a) (j a)) := by
  unfold mg_adj; fun_prop

@[fun_prop] theorem mg_cActive_comp {f : α → CData} (h : PT f) :
    PT (fun a => cActive (f a)) := by
  have q11 : PT (fun q : (α × ℕ) × ℕ => q.1.1) := PT.fst (PT.fst PT.id)
  have q12 : PT (fun q : (α × ℕ) × ℕ => q.1.2) := PT.snd (PT.fst PT.id)
  have q2 : PT (fun q : (α × ℕ) × ℕ => q.2) := PT.snd PT.id
  have hp : PT (fun q : (α × ℕ) × ℕ => decide (q.1.2 < q.2) && mg_adj (f q.1.1) q.1.2 q.2) :=
    PT.and (PT.dec_lt q12 q2) (mg_adj_comp (h.comp q11) q12 q2)
  have p1 : PT (fun p : α × ℕ => p.1) := PT.fst PT.id
  have hf := PT.filter (xs := fun p : α × ℕ => mg_V (f p.1))
    (p := fun (p : α × ℕ) (j : ℕ) => decide (p.2 < j) && mg_adj (f p.1) p.2 j)
    (mg_V_comp (h.comp p1)) hp
  have hm : PT (fun q : (α × ℕ) × ℕ => (q.1.2, q.2)) := PT.prodMk q12 q2
  have hrow := PT.map (f := fun (p : α × ℕ) (j : ℕ) => (p.2, j)) hf hm
  have hc := PT.flatMap (xs := fun a : α => mg_V (f a))
    (f := fun (a : α) (i : ℕ) =>
      ((mg_V (f a)).filter fun (j : ℕ) => decide (i < j) && mg_adj (f a) i j).map
        fun (j : ℕ) => (i, j))
    (mg_V_comp h) hrow
  exact hc

theorem cActive_pt : PT (fun d : CData => cActive d) := mg_cActive_comp PT.id

@[fun_prop] theorem mg_cBetaAt_comp {f : α → CData} {i j : α → ℕ} (h : PT f) (hi : PT i)
    (hj : PT j) : PT (fun a => cBetaAt (f a) (i a) (j a)) := by
  have hmin : PT (fun a => min (i a) (j a)) := PT.min hi hj
  have hmax : PT (fun a => max (i a) (j a)) := PT.max hi hj
  have h1 := PT.listGetD (mg_cBeta_comp h) hmin (PT.const ([] : List (Option ℚ)))
  have h2 := PT.listGetD h1 hmax (PT.const (none : Option ℚ))
  have h3 := PT.getD h2 (PT.const (0 : ℚ))
  exact h3

theorem cBetaAt_pt : PT (fun p : CData × ℕ × ℕ => cBetaAt p.1 p.2.1 p.2.2) :=
  mg_cBetaAt_comp (PT.fst PT.id) (PT.fst (PT.snd PT.id)) (PT.snd (PT.snd PT.id))

@[fun_prop] theorem mg_cTheta_comp {f : α → CData} (h : PT f) : PT (fun a => cTheta (f a)) := by
  unfold cTheta
  have h1 : PT (fun a => ((cActive (f a)).length : ℚ)) :=
    PT.natCast_rat (PT.length (mg_cActive_comp h))
  have h2 : PT (fun a => (cN (f a) : ℚ)) := PT.natCast_rat (mg_cN_comp h)
  have h3 : PT (fun a => cEta (f a)) := mg_cEta_comp h
  fun_prop

theorem cTheta_pt : PT (fun d : CData => cTheta d) := mg_cTheta_comp PT.id

@[fun_prop] theorem mg_cHard_comp {f : α → CData} (h : PT f) : PT (fun a => cHard (f a)) := by
  have q1 : PT (fun q : α × (ℕ × ℕ) => q.1) := PT.fst PT.id
  have q21 : PT (fun q : α × (ℕ × ℕ) => q.2.1) := PT.fst (PT.snd PT.id)
  have q22 : PT (fun q : α × (ℕ × ℕ) => q.2.2) := PT.snd (PT.snd PT.id)
  have hp : PT (fun q : α × (ℕ × ℕ) =>
      decide (cBetaAt (f q.1) q.2.1 q.2.2 < cTheta (f q.1))) :=
    PT.rat_dec_lt (mg_cBetaAt_comp (h.comp q1) q21 q22) (mg_cTheta_comp (h.comp q1))
  have hc := PT.filter (xs := fun a : α => cActive (f a))
    (p := fun (a : α) (e : ℕ × ℕ) => decide (cBetaAt (f a) e.1 e.2 < cTheta (f a)))
    (mg_cActive_comp h) hp
  exact hc

theorem cHard_pt : PT (fun d : CData => cHard d) := mg_cHard_comp PT.id

/-- Membership of an edge in the hard edges is tested in polynomial time. -/
theorem mg_memHard_comp {f : α → CData} {i j : α → ℕ} (h : PT f) (hi : PT i) (hj : PT j) :
    PT (fun a => decide ((i a, j a) ∈ cHard (f a))) :=
  mg_dec_mem_pair (PT.prodMk hi hj) (mg_cHard_comp h)

@[fun_prop] theorem mg_cHardNbr_comp {f : α → CData} {v : α → ℕ} (h : PT f) (hv : PT v) :
    PT (fun a => cHardNbr (f a) (v a)) := by
  have q1 : PT (fun q : α × ℕ => q.1) := PT.fst PT.id
  have q2 : PT (fun q : α × ℕ => q.2) := PT.snd PT.id
  have hf1 := h.comp q1
  have hv1 := hv.comp q1
  have hp : PT (fun q : α × ℕ =>
      decide ((v q.1, q.2) ∈ cHard (f q.1)) || decide ((q.2, v q.1) ∈ cHard (f q.1))) :=
    PT.or (mg_memHard_comp hf1 hv1 q2) (mg_memHard_comp hf1 q2 hv1)
  have hc := PT.filter (xs := fun a : α => mg_V (f a))
    (p := fun (a : α) (u : ℕ) =>
      decide ((v a, u) ∈ cHard (f a)) || decide ((u, v a) ∈ cHard (f a)))
    (mg_V_comp h) hp
  exact hc

theorem cHardNbr_pt : PT (fun p : CData × ℕ => cHardNbr p.1 p.2) :=
  mg_cHardNbr_comp (PT.fst PT.id) (PT.snd PT.id)

end GraphPT

/-! ## Breadth-first search: classes and levels -/

/-- One round of breadth-first search: add every hard neighbour of the current set. -/
def mg_expand (d : CData) (B : List ℕ) : List ℕ :=
  (mg_V d).filter fun u => decide (u ∈ B) ||
    B.any fun w => decide ((w, u) ∈ cHard d) || decide ((u, w) ∈ cHard d)

/-- Add the next ball in front of the list of balls. -/
def mg_grow (d : CData) (L : List (List ℕ)) : List (List ℕ) :=
  mg_expand d (L.head?.getD []) :: L

/-- The balls of radii `n, n-1, …, 0` around `r`, largest first. -/
def mg_layers (d : CData) (r : ℕ) : List (List ℕ) :=
  (mg_grow d)^[(cAdj d).length] [[r]]

/-- The hard class of `r`: the ball of radius `n`. -/
def cCls (d : CData) (r : ℕ) : List ℕ := (mg_layers d r).head?.getD []

/-- The level of `v` from `r`: the number of balls of radius `≤ n` missing `v`. -/
def cLvl (d : CData) (r v : ℕ) : ℕ := (mg_layers d r).countP fun B => !decide (v ∈ B)

theorem mg_hard_iff' (s : Estimator.Setup) (u v : Fin s.g.n) :
    ((u.val, v.val) ∈ cHard (cdata s) ∨ (v.val, u.val) ∈ cHard (cdata s)) ↔
      adjacent s.hardEdges u v := by
  have h := mg_hard_iff s u v
  simp only [Bool.or_eq_true, decide_eq_true_eq] at h
  exact h

theorem mg_expand_spec (s : Estimator.Setup) (B : Finset (Fin s.g.n)) :
    mg_expand (cdata s) (vlist B) = vlist (B ∪ B.biUnion (hardNbr s)) := by
  refine mg_eq_vlist ((mg_V_pairwise _).filter _) fun x => ?_
  unfold mg_expand
  rw [List.mem_filter, mg_mem_V, cAdj_length]
  simp only [Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true, Finset.mem_union,
    Finset.mem_biUnion]
  constructor
  · rintro ⟨hx, h⟩
    refine ⟨hx, ?_⟩
    rcases h with h | ⟨w, hw, hwx⟩
    · exact Or.inl (mg_mem_vlist.mp h).2
    · obtain ⟨hw', hwB⟩ := mg_mem_vlist.mp hw
      exact Or.inr ⟨⟨w, hw'⟩, hwB, mem_hardNbr.mpr ((mg_hard_iff' s ⟨w, hw'⟩ ⟨x, hx⟩).mp hwx)⟩
  · rintro ⟨hx, h⟩
    refine ⟨hx, ?_⟩
    rcases h with h | ⟨w, hw, hwx⟩
    · exact Or.inl (mg_mem_vlist.mpr ⟨hx, h⟩)
    · exact Or.inr ⟨w.val, mg_mem_vlist_val.mpr hw,
        (mg_hard_iff' s w ⟨x, hx⟩).mpr (mem_hardNbr.mp hwx)⟩

theorem mg_rev_range_succ {β : Type*} (g : ℕ → β) (k : ℕ) :
    ((List.range (k + 1)).map g).reverse = g k :: ((List.range k).map g).reverse := by
  rw [List.range_succ, List.map_append, List.reverse_append]
  rfl

theorem mg_iter_spec (s : Estimator.Setup) (r : Fin s.g.n) (k : ℕ) :
    (mg_grow (cdata s))^[k] [[r.val]] =
      ((List.range (k + 1)).map fun j => vlist (ball s r j)).reverse := by
  induction k with
  | zero =>
    rw [Function.iterate_zero_apply, mg_rev_range_succ, ball_zero, mg_vlist_singleton]
    rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, mg_rev_range_succ (fun j => vlist (ball s r j)) (k + 1)]
    unfold mg_grow
    rw [mg_rev_range_succ (fun j => vlist (ball s r j)) k]
    simp only [List.head?_cons, Option.getD_some]
    rw [mg_expand_spec, ← ball_succ]

/-! ### The balls stabilize after `n` rounds -/

theorem mg_ball_stable (s : Estimator.Setup) (r : Fin s.g.n) {k : ℕ}
    (h : ball s r (k + 1) = ball s r k) : ∀ m, k ≤ m → ball s r m = ball s r k := by
  intro m hm
  induction m, hm using Nat.le_induction with
  | base => rfl
  | succ m _ ih => rw [ball_succ, ih, ← ball_succ, h]

theorem mg_cls_eq_ball (s : Estimator.Setup) (r : Fin s.g.n) {k : ℕ}
    (h : ball s r (k + 1) = ball s r k) : cls s r = ball s r k := by
  apply Finset.Subset.antisymm
  · intro v hv
    obtain ⟨j, hj⟩ := exists_mem_ball s hv
    rcases le_total j k with hjk | hkj
    · exact ball_mono s r hjk hj
    · rwa [mg_ball_stable s r h j hkj] at hj
  · exact ball_subset_cls s r k

theorem mg_ball_card (s : Estimator.Setup) (r : Fin s.g.n) :
    ∀ k, ball s r k = cls s r ∨ k + 1 ≤ (ball s r k).card := by
  intro k
  induction k with
  | zero =>
    right
    rw [ball_zero, Finset.card_singleton]
  | succ k ih =>
    rcases ih with h | h
    · left
      apply Finset.Subset.antisymm (ball_subset_cls s r _)
      rw [← h]
      exact ball_subset_succ s r k
    · by_cases he : ball s r (k + 1) = ball s r k
      · left
        rw [he]
        exact (mg_cls_eq_ball s r he).symm
      · right
        have hss : ball s r k ⊂ ball s r (k + 1) :=
          Finset.ssubset_iff_subset_ne.mpr ⟨ball_subset_succ s r k, Ne.symm he⟩
        have := Finset.card_lt_card hss
        omega

/-- After `n` rounds the ball is the whole hard class. -/
theorem mg_ball_n (s : Estimator.Setup) (r : Fin s.g.n) : ball s r s.g.n = cls s r := by
  rcases mg_ball_card s r s.g.n with h | h
  · exact h
  · exfalso
    have h1 := Finset.card_le_univ (ball s r s.g.n)
    rw [Fintype.card_fin] at h1
    omega

theorem mg_layers_cdata (s : Estimator.Setup) (r : Fin s.g.n) :
    mg_layers (cdata s) r.val =
      ((List.range (s.g.n + 1)).map fun j => vlist (ball s r j)).reverse := by
  unfold mg_layers
  rw [cAdj_length]
  exact mg_iter_spec s r s.g.n

theorem cCls_spec (s : Estimator.Setup) (r : Fin s.g.n) :
    cCls (cdata s) r.val = vlist (cls s r) := by
  unfold cCls
  rw [mg_layers_cdata, mg_rev_range_succ]
  simp only [List.head?_cons, Option.getD_some]
  rw [mg_ball_n]

theorem mg_countP_range_lt (m N : ℕ) :
    (List.range N).countP (fun j => decide (j < m)) = min m N := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [List.range_succ, List.countP_append, ih, List.countP_singleton]
    by_cases h : N < m
    · rw [if_pos (decide_eq_true h)]
      omega
    · rw [if_neg (by simpa using h)]
      omega

theorem mg_not_mem_ball_iff (s : Estimator.Setup) {r v : Fin s.g.n} (hv : v ∈ cls s r)
    (j : ℕ) : v ∉ ball s r j ↔ j < lvl s r v := by
  constructor
  · intro h
    by_contra hj
    exact h (ball_mono s r (not_lt.mp hj) (lvl_mem s hv))
  · intro hj
    exact not_mem_ball_lt s hj

theorem cLvl_spec (s : Estimator.Setup) {r v : Fin s.g.n} (hv : v ∈ cls s r) :
    cLvl (cdata s) r.val v.val = lvl s r v := by
  unfold cLvl
  rw [mg_layers_cdata, List.countP_reverse, List.countP_map]
  have hle : lvl s r v ≤ s.g.n := lvl_le s (by rw [mg_ball_n]; exact hv)
  have hc : ((List.range (s.g.n + 1)).countP
      ((fun B => !decide (v.val ∈ B)) ∘ fun j => vlist (ball s r j))) =
      (List.range (s.g.n + 1)).countP (fun j => decide (j < lvl s r v)) := by
    refine List.countP_congr fun j _ => ?_
    simp only [Function.comp_apply, Bool.not_eq_true', decide_eq_false_iff_not,
      decide_eq_true_eq, mg_mem_vlist_val]
    exact mg_not_mem_ball_iff s hv j
  rw [hc, mg_countP_range_lt]
  omega

/-- The class is strictly increasing on every input. -/
theorem mg_cCls_pairwise (d : CData) (r : ℕ) : (cCls d r).Pairwise (· < ·) := by
  unfold cCls mg_layers
  generalize (cAdj d).length = k
  cases k with
  | zero => simp
  | succ k =>
    rw [Function.iterate_succ_apply']
    unfold mg_grow
    simp only [List.head?_cons, Option.getD_some]
    exact (mg_V_pairwise d).filter _

theorem mg_cCls_nodup (d : CData) (r : ℕ) : (cCls d r).Nodup :=
  (mg_cCls_pairwise d r).nodup

/-! ## The order of Lemma 11.2 -/

/-- The class of `r` by nonincreasing level (a stable sort of the increasing class). -/
def cHardOrder (d : CData) (r : ℕ) : List ℕ :=
  (cCls d r).mergeSort (fun a b => decide (cLvl d r b ≤ cLvl d r a))

theorem mg_not_pair_pair {β : Type*} {l : List β} (hl : l.Nodup) {a b : β}
    (h1 : List.Sublist [a, b] l) (h2 : List.Sublist [b, a] l) : False := by
  induction l with
  | nil => exact absurd h1.length_le (by simp)
  | cons c l ih =>
    rw [List.nodup_cons] at hl
    rw [List.sublist_cons_iff] at h1 h2
    rcases h1 with h1 | ⟨t, ht, h1⟩ <;> rcases h2 with h2 | ⟨t', ht', h2⟩
    · exact ih hl.2 h1 h2
    · obtain ⟨hb, -⟩ := List.cons.inj ht'
      exact hl.1 (hb ▸ h1.subset (by simp))
    · obtain ⟨ha, -⟩ := List.cons.inj ht
      exact hl.1 (ha ▸ h2.subset (by simp))
    · obtain ⟨ha, ht1⟩ := List.cons.inj ht
      obtain ⟨hb, -⟩ := List.cons.inj ht'
      subst ht1
      exact hl.1 (hb ▸ h1.subset (by simp))

theorem mg_pair_or {β : Type*} {l : List β} {a b : β} (ha : a ∈ l) (hb : b ∈ l)
    (hab : a ≠ b) : List.Sublist [a, b] l ∨ List.Sublist [b, a] l := by
  induction l with
  | nil => simp at ha
  | cons c l ih =>
    rcases List.mem_cons.mp ha with hac | ha'
    · subst hac
      have hb' : b ∈ l := by
        rcases List.mem_cons.mp hb with h | h
        · exact absurd h.symm hab
        · exact h
      exact Or.inl (List.Sublist.cons_cons _ (List.singleton_sublist.mpr hb'))
    · rcases List.mem_cons.mp hb with hbc | hb'
      · subst hbc
        exact Or.inr (List.Sublist.cons_cons _ (List.singleton_sublist.mpr ha'))
      · rcases ih ha' hb' with h | h
        · exact Or.inl (h.cons _)
        · exact Or.inr (h.cons _)

/-- Two stable sorts agree on a duplicate-free list, also when the relation is not
antisymmetric. -/
theorem mg_mergeSort_eq_insertionSort {β : Type*} (r : β → β → Prop) [DecidableRel r]
    (htot : ∀ a b, r a b ∨ r b a) (htrans : ∀ a b c, r a b → r b c → r a c)
    {l : List β} (hl : l.Nodup) :
    l.mergeSort (fun a b => decide (r a b)) = l.insertionSort r := by
  have : Std.Total r := ⟨htot⟩
  have : IsTrans β r := ⟨htrans⟩
  have btrans : ∀ a b c : β, decide (r a b) = true → decide (r b c) = true →
      decide (r a c) = true := by
    intro a b c h1 h2
    simp only [decide_eq_true_eq] at h1 h2 ⊢
    exact htrans a b c h1 h2
  have btot : ∀ a b : β, (decide (r a b) || decide (r b a)) = true := by
    intro a b
    simp only [Bool.or_eq_true, decide_eq_true_eq]
    exact htot a b
  have hp1 : (l.mergeSort (fun a b => decide (r a b))).Perm l := List.mergeSort_perm _ _
  have hp2 : (l.insertionSort r).Perm l := List.perm_insertionSort _ _
  have key : ∀ M : List β, M.Perm l → M.Pairwise r →
      (∀ a b, r a b → List.Sublist [a, b] l → List.Sublist [a, b] M) →
      M.Pairwise (fun a b => r a b ∧ (r b a → List.Sublist [a, b] l)) := by
    intro M hp hs hstab
    have hn : M.Nodup := hp.nodup_iff.mpr hl
    refine List.pairwise_of_forall_sublist fun {a b} hab => ⟨hs.forall_sublist hab, fun hba => ?_⟩
    have ha : a ∈ l := hp.subset (hab.subset (by simp))
    have hb : b ∈ l := hp.subset (hab.subset (by simp))
    have hne : a ≠ b := by
      intro e
      subst e
      have := hn.sublist hab
      simp at this
    rcases mg_pair_or ha hb hne with h | h
    · exact h
    · exact (mg_not_pair_pair hn hab (hstab b a hba h)).elim
  have hT1 := key _ hp1
    ((List.pairwise_mergeSort btrans btot l).imp fun h => of_decide_eq_true h)
    (fun a b hab h => List.pair_sublist_mergeSort btrans btot (decide_eq_true hab) h)
  have hT2 := key _ hp2 (List.pairwise_insertionSort r l)
    (fun a b hab h => List.pair_sublist_insertionSort hab h)
  refine List.Perm.eq_of_pairwise ?_ hT1 hT2 (hp1.trans hp2.symm)
  intro a b _ _ hab hba
  exact (mg_not_pair_pair hl (hab.2 hba.1) (hba.2 hab.1)).elim

/-- The order computed by an insertion sort of pairs `(level, vertex)` under a fixed
relation. -/
theorem mg_hardOrder_eq (d : CData) (r : ℕ) :
    cHardOrder d r = (((cCls d r).map fun v => (cLvl d r v, v)).insertionSort
      (fun x y : ℕ × ℕ => y.1 ≤ x.1)).map Prod.snd := by
  unfold cHardOrder
  rw [mg_mergeSort_eq_insertionSort (fun a b => cLvl d r b ≤ cLvl d r a)
    (fun a b => le_total _ _) (fun a b c h1 h2 => le_trans h2 h1) (mg_cCls_nodup d r)]
  rw [← List.map_insertionSort (fun a b => cLvl d r b ≤ cLvl d r a)
    (fun x y : ℕ × ℕ => y.1 ≤ x.1) (fun v => (cLvl d r v, v)) _ (fun a _ b _ => Iff.rfl),
    List.map_map]
  exact (List.map_id' _).symm

theorem cHardOrder_spec (s : Estimator.Setup) (r : Fin s.g.n) :
    cHardOrder (cdata s) r.val = (hardOrder s r).map Fin.val := by
  unfold cHardOrder hardOrder
  rw [cCls_spec]
  unfold vlist
  symm
  refine List.map_mergeSort fun a ha b hb => ?_
  rw [Finset.mem_sort] at ha hb
  rw [cLvl_spec s ha, cLvl_spec s hb]

/-! ## Components -/

/-- The hard components, one sorted list per class, listed by representative. -/
def cComps (d : CData) : List (List ℕ) :=
  ((mg_V d).filter fun r => (cCls d r).all fun v => decide (r ≤ v)).map fun r => cCls d r

theorem mg_isRep_iff (s : Estimator.Setup) (r : Fin s.g.n) :
    ((cCls (cdata s) r.val).all fun v => decide (r.val ≤ v)) = true ↔
      ∀ v ∈ cls s r, r ≤ v := by
  rw [cCls_spec, List.all_eq_true]
  constructor
  · intro h v hv
    have := h v.val (mg_mem_vlist_val.mpr hv)
    rw [decide_eq_true_eq] at this
    exact this
  · intro h x hx
    obtain ⟨hx', hxS⟩ := mg_mem_vlist.mp hx
    have := h ⟨x, hx'⟩ hxS
    rw [decide_eq_true_eq]
    exact this

theorem mg_mem_cComps (s : Estimator.Setup) (L : List ℕ) :
    L ∈ cComps (cdata s) ↔ ∃ C ∈ components Finset.univ s.hardEdges, vlist C = L := by
  unfold cComps
  rw [List.mem_map]
  constructor
  · rintro ⟨r, hr, rfl⟩
    rw [List.mem_filter, mg_mem_V, cAdj_length] at hr
    exact ⟨cls s ⟨r, hr.1⟩, cls_mem_components s _, (cCls_spec s ⟨r, hr.1⟩).symm⟩
  · rintro ⟨C, hC, rfl⟩
    obtain ⟨i, rfl⟩ := exists_cls_of_mem_components s hC
    have hne : (cls s i).Nonempty := ⟨i, mem_cls_self s i⟩
    have hm : cls s i = cls s ((cls s i).min' hne) :=
      cls_eq_of_mem s hC ((cls s i).min'_mem hne)
    refine ⟨((cls s i).min' hne).val, ?_, ?_⟩
    · rw [List.mem_filter, mg_mem_V, cAdj_length]
      refine ⟨((cls s i).min' hne).2, (mg_isRep_iff s _).mpr fun v hv => ?_⟩
      rw [← hm] at hv
      exact (cls s i).min'_le v hv
    · rw [cCls_spec, ← hm]

theorem cComps_spec (s : Estimator.Setup) (C : Finset (Fin s.g.n)) :
    C ∈ components Finset.univ s.hardEdges ↔ vlist C ∈ cComps (cdata s) := by
  rw [mg_mem_cComps]
  constructor
  · intro hC
    exact ⟨C, hC, rfl⟩
  · rintro ⟨C', hC', he⟩
    rwa [← mg_vlist_injective he]

/-- Each component is the class of its least vertex `C.min'`, the vertex left out by
`partialCount`; it heads the sorted list. -/
theorem cComps_rep (s : Estimator.Setup) {C : Finset (Fin s.g.n)}
    (hC : C ∈ components Finset.univ s.hardEdges) (h : C.Nonempty) :
    C = cls s (C.min' h) ∧ vlist C = cCls (cdata s) (C.min' h).val ∧
      (vlist C).head? = some (C.min' h).val := by
  have e := cls_eq_of_mem s hC (C.min'_mem h)
  refine ⟨e, ?_, mg_vlist_head? h⟩
  rw [cCls_spec, ← e]

theorem mg_cComps_nodup (s : Estimator.Setup) : (cComps (cdata s)).Nodup := by
  unfold cComps
  refine List.Nodup.map_on ?_ ((mg_V_pairwise _).nodup.filter _)
  intro x hx y hy hxy
  rw [List.mem_filter, mg_mem_V, cAdj_length] at hx hy
  have hx' := (mg_isRep_iff s ⟨x, hx.1⟩).mp hx.2
  have hy' := (mg_isRep_iff s ⟨y, hy.1⟩).mp hy.2
  rw [cCls_spec s ⟨x, hx.1⟩, cCls_spec s ⟨y, hy.1⟩] at hxy
  have e := mg_vlist_injective hxy
  have h1 : (⟨y, hy.1⟩ : Fin s.g.n) ∈ cls s ⟨x, hx.1⟩ := by
    rw [e]; exact mem_cls_self s _
  have h2 : (⟨x, hx.1⟩ : Fin s.g.n) ∈ cls s ⟨y, hy.1⟩ := by
    rw [← e]; exact mem_cls_self s _
  have h3 : (⟨x, hx.1⟩ : Fin s.g.n) ≤ ⟨y, hy.1⟩ := hx' _ h1
  have h4 : (⟨y, hy.1⟩ : Fin s.g.n) ≤ ⟨x, hx.1⟩ := hy' _ h2
  rw [Fin.mk_le_mk] at h3 h4
  omega

/-- Products over the hard components are products over `cComps`. -/
theorem mg_cComps_prod (s : Estimator.Setup) {M : Type*} [CommMonoid M] (F : List ℕ → M) :
    ∏ C ∈ components Finset.univ s.hardEdges, F (vlist C) =
      ((cComps (cdata s)).map F).prod := by
  rw [← List.prod_toFinset F (mg_cComps_nodup s)]
  have himg : (cComps (cdata s)).toFinset =
      (components Finset.univ s.hardEdges).image vlist := by
    ext L
    rw [List.mem_toFinset, mg_mem_cComps, Finset.mem_image]
  rw [himg, Finset.prod_image]
  intro C _ D _ h
  exact mg_vlist_injective h

/-! ## Polynomial time: search, order, components -/

section SearchPT
variable {α : Type*} [Code α]

@[fun_prop] theorem mg_expand_comp {f : α → CData} {B : α → List ℕ} (h : PT f) (hB : PT B) :
    PT (fun a => mg_expand (f a) (B a)) := by
  have q1 : PT (fun q : α × ℕ => q.1) := PT.fst PT.id
  have q2 : PT (fun q : α × ℕ => q.2) := PT.snd PT.id
  have r11 : PT (fun q : (α × ℕ) × ℕ => q.1.1) := PT.fst (PT.fst PT.id)
  have r12 : PT (fun q : (α × ℕ) × ℕ => q.1.2) := PT.snd (PT.fst PT.id)
  have r2 : PT (fun q : (α × ℕ) × ℕ => q.2) := PT.snd PT.id
  have hf2 := h.comp r11
  have hany0 : PT (fun q : (α × ℕ) × ℕ =>
      decide ((q.2, q.1.2) ∈ cHard (f q.1.1)) || decide ((q.1.2, q.2) ∈ cHard (f q.1.1))) :=
    PT.or (mg_memHard_comp hf2 r2 r12) (mg_memHard_comp hf2 r12 r2)
  have hany := PT.any (xs := fun q : α × ℕ => B q.1)
    (p := fun (q : α × ℕ) (w : ℕ) =>
      decide ((w, q.2) ∈ cHard (f q.1)) || decide ((q.2, w) ∈ cHard (f q.1)))
    (hB.comp q1) hany0
  have hp : PT (fun q : α × ℕ => decide (q.2 ∈ B q.1) ||
      (B q.1).any fun (w : ℕ) =>
        decide ((w, q.2) ∈ cHard (f q.1)) || decide ((q.2, w) ∈ cHard (f q.1))) :=
    PT.or (mg_dec_mem_nat q2 (hB.comp q1)) hany
  have hc := PT.filter (xs := fun a : α => mg_V (f a))
    (p := fun (a : α) (u : ℕ) => decide (u ∈ B a) ||
      (B a).any fun (w : ℕ) => decide ((w, u) ∈ cHard (f a)) || decide ((u, w) ∈ cHard (f a)))
    (mg_V_comp h) hp
  exact hc

@[fun_prop] theorem mg_grow_comp {f : α → CData} {L : α → List (List ℕ)} (h : PT f)
    (hL : PT L) : PT (fun a => mg_grow (f a) (L a)) := by
  have hh : PT (fun a => (L a).head?.getD []) := PT.getD (PT.head? hL) (PT.const [])
  exact PT.cons (mg_expand_comp h hh) hL

/-- The balls grow by at most one sublist of the vertex list per round. -/
theorem mg_grow_size {f : α → CData} (h : PT f) :
    ∃ B : Bit.Budget, ∀ (a : α) (L : List (List ℕ)),
      size (mg_grow (f a) L) ≤ size L + B.atSize (size a) := by
  obtain ⟨B, hB⟩ := ((PB.const 2).mul (mg_V_comp h).size_le).add (PB.const 3)
  refine ⟨B, fun a L => ?_⟩
  have h1 := size_cons_le (mg_expand (f a) (L.head?.getD [])) L
  have h2 : size (mg_expand (f a) (L.head?.getD [])) ≤ size (mg_V (f a)) :=
    size_sublist List.filter_sublist
  have h3 := hB a
  beta_reduce at h3
  unfold mg_grow
  omega

@[fun_prop] theorem mg_layers_comp {f : α → CData} {r : α → ℕ} (h : PT f) (hr : PT r) :
    PT (fun a => mg_layers (f a) (r a)) := by
  have hlen : PT (fun a => (cAdj (f a)).length) := PT.length (mg_cAdj_comp h)
  have hw : PT (fun a => Word.unary (size (cAdj (f a)))) := PT.unary_size (mg_cAdj_comp h)
  have hc : PT (fun a => Word.unary (cAdj (f a)).length) :=
    PT.unary hlen hw fun a => by rw [Word.len_unary]; exact length_le_size _
  have h0 : PT (fun a => [[r a]]) := PT.cons (PT.cons hr (PT.const [])) (PT.const [])
  have p1 : PT (fun p : α × List (List ℕ) => p.1) := PT.fst PT.id
  have p2 : PT (fun p : α × List (List ℕ) => p.2) := PT.snd PT.id
  have hstep : PT (fun p : α × List (List ℕ) => mg_grow (f p.1) p.2) :=
    mg_grow_comp (h.comp p1) p2
  have hit := PT.iterate_growth (c := fun a => Word.unary (cAdj (f a)).length)
    (s₀ := fun a => [[r a]]) (f := fun (a : α) (L : List (List ℕ)) => mg_grow (f a) L)
    hc h0 hstep (mg_grow_size h)
  refine hit.congr fun a => ?_
  rw [Word.len_unary]
  rfl

@[fun_prop] theorem mg_cCls_comp {f : α → CData} {r : α → ℕ} (h : PT f) (hr : PT r) :
    PT (fun a => cCls (f a) (r a)) :=
  PT.getD (PT.head? (mg_layers_comp h hr)) (PT.const [])

theorem cCls_pt : PT (fun p : CData × ℕ => cCls p.1 p.2) :=
  mg_cCls_comp (PT.fst PT.id) (PT.snd PT.id)

@[fun_prop] theorem mg_cLvl_comp {f : α → CData} {r v : α → ℕ} (h : PT f) (hr : PT r)
    (hv : PT v) : PT (fun a => cLvl (f a) (r a) (v a)) := by
  have p1 : PT (fun q : α × List ℕ => q.1) := PT.fst PT.id
  have p2 : PT (fun q : α × List ℕ => q.2) := PT.snd PT.id
  have hp : PT (fun q : α × List ℕ => !decide (v q.1 ∈ q.2)) :=
    PT.not (mg_dec_mem_nat (hv.comp p1) p2)
  have hc := PT.countP (xs := fun a : α => mg_layers (f a) (r a))
    (p := fun (a : α) (B : List ℕ) => !decide (v a ∈ B)) (mg_layers_comp h hr) hp
  exact hc

theorem cLvl_pt : PT (fun p : CData × ℕ × ℕ => cLvl p.1 p.2.1 p.2.2) :=
  mg_cLvl_comp (PT.fst PT.id) (PT.fst (PT.snd PT.id)) (PT.snd (PT.snd PT.id))

@[fun_prop] theorem mg_cHardOrder_comp {f : α → CData} {r : α → ℕ} (h : PT f) (hr : PT r) :
    PT (fun a => cHardOrder (f a) (r a)) := by
  have hcls := mg_cCls_comp h hr
  have q1 : PT (fun q : α × ℕ => q.1) := PT.fst PT.id
  have q2 : PT (fun q : α × ℕ => q.2) := PT.snd PT.id
  have hg : PT (fun q : α × ℕ => (cLvl (f q.1) (r q.1) q.2, q.2)) :=
    PT.prodMk (mg_cLvl_comp (h.comp q1) (hr.comp q1) q2) q2
  have hmap := PT.map (xs := fun a : α => cCls (f a) (r a))
    (f := fun (a : α) (v : ℕ) => (cLvl (f a) (r a) v, v)) hcls hg
  have hR : PT (fun p : (ℕ × ℕ) × (ℕ × ℕ) => decide (p.2.1 ≤ p.1.1)) :=
    PT.dec_le (PT.fst (PT.snd PT.id)) (PT.fst (PT.fst PT.id))
  have hsort := PT.insertionSort (fun x y : ℕ × ℕ => y.1 ≤ x.1) hR hmap
  have hsnd : PT (fun q : α × (ℕ × ℕ) => q.2.2) := PT.snd (PT.snd PT.id)
  have hres := PT.map (f := fun (_ : α) (x : ℕ × ℕ) => x.2) hsort hsnd
  exact hres.congr fun a => (mg_hardOrder_eq (f a) (r a)).symm

theorem cHardOrder_pt : PT (fun p : CData × ℕ => cHardOrder p.1 p.2) :=
  mg_cHardOrder_comp (PT.fst PT.id) (PT.snd PT.id)

@[fun_prop] theorem mg_cComps_comp {f : α → CData} (h : PT f) : PT (fun a => cComps (f a)) := by
  have q1 : PT (fun q : α × ℕ => q.1) := PT.fst PT.id
  have q2 : PT (fun q : α × ℕ => q.2) := PT.snd PT.id
  have hcls : PT (fun q : α × ℕ => cCls (f q.1) q.2) := mg_cCls_comp (h.comp q1) q2
  have hle : PT (fun q : (α × ℕ) × ℕ => decide (q.1.2 ≤ q.2)) :=
    PT.dec_le (PT.snd (PT.fst PT.id)) (PT.snd PT.id)
  have hall := PT.all (xs := fun q : α × ℕ => cCls (f q.1) q.2)
    (p := fun (q : α × ℕ) (v : ℕ) => decide (q.2 ≤ v)) hcls hle
  have hfil := PT.filter (xs := fun a : α => mg_V (f a))
    (p := fun (a : α) (r : ℕ) => (cCls (f a) r).all fun (v : ℕ) => decide (r ≤ v))
    (mg_V_comp h) hall
  have hc := PT.map (f := fun (a : α) (r : ℕ) => cCls (f a) r) hfil hcls
  exact hc

theorem cComps_pt : PT (fun d : CData => cComps d) := mg_cComps_comp PT.id

end SearchPT

end Forest.Est
