import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Data.Rat.Lemmas
import Mathlib.Data.Nat.Size

set_option autoImplicit false
noncomputable section
open scoped Classical
namespace Forest.Est

/-! ### Echelon bases -/

/-- An echelon basis: pivots strictly increasing, each row is `1` at its pivot, `0` at every
other pivot and `0` before its pivot. -/
def IsRref {m : ℕ} (B : List (Fin m × (Fin m → ℚ))) : Prop :=
  B.Pairwise (fun x y => x.1 < y.1) ∧ (∀ x ∈ B, x.2 x.1 = 1) ∧
    (∀ x ∈ B, ∀ y ∈ B, x.1 ≠ y.1 → x.2 y.1 = 0) ∧ (∀ x ∈ B, ∀ i, i < x.1 → x.2 i = 0)

/-- Subtract the pivot components. -/
def rrefReduce {m : ℕ} (B : List (Fin m × (Fin m → ℚ))) (c : Fin m → ℚ) : Fin m → ℚ :=
  c - (B.map fun x => c x.1 • x.2).sum

/-- Insert a row into a list sorted by pivots. -/
def rr_ins {m : ℕ} (x : Fin m × (Fin m → ℚ)) :
    List (Fin m × (Fin m → ℚ)) → List (Fin m × (Fin m → ℚ))
  | [] => [x]
  | y :: ys => if x.1 < y.1 then x :: y :: ys else y :: rr_ins x ys

theorem rr_ne {m : ℕ} {d : Fin m → ℚ} (h : d ≠ 0) :
    (Finset.univ.filter fun i => d i ≠ 0).Nonempty := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp h
  exact ⟨i, by simpa using hi⟩

/-- The least index of a nonzero entry. -/
def rr_piv {m : ℕ} (d : Fin m → ℚ) (h : d ≠ 0) : Fin m :=
  (Finset.univ.filter fun i => d i ≠ 0).min' (rr_ne h)

/-- The new echelon basis after adding the reduced vector `d` with pivot `p`. -/
def rr_new {m : ℕ} (B : List (Fin m × (Fin m → ℚ))) (d : Fin m → ℚ) (p : Fin m) :
    List (Fin m × (Fin m → ℚ)) :=
  rr_ins (p, (d p)⁻¹ • d) (B.map fun x => (x.1, x.2 - x.2 p • ((d p)⁻¹ • d)))

/-- Insert one vector (no change if it already lies in the span). -/
def rrefInsert {m : ℕ} (B : List (Fin m × (Fin m → ℚ))) (c : Fin m → ℚ) :
    List (Fin m × (Fin m → ℚ)) :=
  if h : rrefReduce B c = 0 then B else rr_new B (rrefReduce B c) (rr_piv _ h)

def rrefSpan {m : ℕ} (B : List (Fin m × (Fin m → ℚ))) : Submodule ℚ (Fin m → ℚ) :=
  Submodule.span ℚ {v | ∃ p, (p, v) ∈ B}

/-- Inserting a list of generators. -/
def rrefOf {m : ℕ} (G : List (Fin m → ℚ)) : List (Fin m × (Fin m → ℚ)) := G.foldl rrefInsert []

/-! ### Basic lemmas -/

theorem isRref_nil {m : ℕ} : IsRref ([] : List (Fin m × (Fin m → ℚ))) := by
  simp [IsRref]

theorem rr_piv_spec {m : ℕ} {d : Fin m → ℚ} (h : d ≠ 0) :
    d (rr_piv d h) ≠ 0 ∧ ∀ i, i < rr_piv d h → d i = 0 := by
  constructor
  · exact (Finset.mem_filter.mp (Finset.min'_mem _ (rr_ne h))).2
  · intro i hi
    by_contra hne
    have : rr_piv d h ≤ i := Finset.min'_le _ _ (by simpa using hne)
    exact absurd hi (not_lt.mpr this)

theorem rr_mem_ins {m : ℕ} (x z : Fin m × (Fin m → ℚ)) :
    ∀ L : List (Fin m × (Fin m → ℚ)), z ∈ rr_ins x L ↔ z = x ∨ z ∈ L
  | [] => by simp [rr_ins]
  | y :: ys => by
    unfold rr_ins
    split_ifs
    · simp
    · rw [List.mem_cons, rr_mem_ins x z ys, List.mem_cons]
      tauto

theorem rr_pairwise_ins {m : ℕ} (x : Fin m × (Fin m → ℚ)) :
    ∀ L : List (Fin m × (Fin m → ℚ)), L.Pairwise (fun a b => a.1 < b.1) →
      (∀ y ∈ L, y.1 ≠ x.1) → (rr_ins x L).Pairwise (fun a b => a.1 < b.1)
  | [] => by simp [rr_ins]
  | y :: ys => by
    intro hL hx
    rw [List.pairwise_cons] at hL
    unfold rr_ins
    split_ifs with hxy
    · refine List.Pairwise.cons ?_ (List.Pairwise.cons hL.1 hL.2)
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hz
      · exact hxy
      · exact lt_trans hxy (hL.1 z hz)
    · have hyx : y.1 < x.1 :=
        lt_of_le_of_ne (not_lt.mp hxy) (hx y (List.mem_cons_self))
      refine List.Pairwise.cons ?_ (rr_pairwise_ins x ys hL.2 fun z hz => hx z
        (List.mem_cons_of_mem _ hz))
      intro z hz
      rcases (rr_mem_ins x z ys).mp hz with rfl | hz
      · exact hyx
      · exact hL.1 z hz

theorem length_le {m : ℕ} {B : List (Fin m × (Fin m → ℚ))} (hB : IsRref B) : B.length ≤ m := by
  have hnd : (B.map Prod.fst).Nodup := by
    rw [List.Nodup, List.pairwise_map]
    exact hB.1.imp fun h => ne_of_lt h
  have := hnd.length_le_card
  simpa using this

/-! ### Pivots and the reduction -/

theorem rr_inj {m : ℕ} {B : List (Fin m × (Fin m → ℚ))} (hB : IsRref B) {i j : ℕ}
    (hi : i < B.length) (hj : j < B.length) (h : B[i].1 = B[j].1) : i = j := by
  have hp := List.pairwise_iff_getElem.mp hB.1
  rcases lt_trichotomy i j with hij | hij | hij
  · exact absurd h (ne_of_lt (hp i j hi hj hij))
  · exact hij
  · exact absurd h (ne_of_gt (hp j i hj hi hij))

/-- Row `j` evaluated at pivot `l` is the Kronecker delta. -/
theorem rr_delta {m : ℕ} {B : List (Fin m × (Fin m → ℚ))} (hB : IsRref B)
    (j l : Fin B.length) : B[j.1].2 B[l.1].1 = if j = l then 1 else 0 := by
  split_ifs with h
  · subst h; exact hB.2.1 _ (List.getElem_mem _)
  · exact hB.2.2.1 _ (List.getElem_mem _) _ (List.getElem_mem _)
      (fun h' => h (Fin.ext (rr_inj hB _ _ h')))

theorem rr_sum_fin {m : ℕ} (B : List (Fin m × (Fin m → ℚ)))
    (f : Fin m × (Fin m → ℚ) → (Fin m → ℚ)) :
    (B.map f).sum = ∑ l : Fin B.length, f B[l.1] := (Fin.sum_univ_fun_getElem B f).symm

theorem rr_eval {m : ℕ} {B : List (Fin m × (Fin m → ℚ))} (hB : IsRref B)
    (a : Fin B.length → ℚ) (l : Fin B.length) :
    (∑ j : Fin B.length, a j • B[j.1].2) B[l.1].1 = a l := by
  rw [Finset.sum_apply, Finset.sum_eq_single l]
  · simp [rr_delta hB]
  · intro j _ hj; simp [rr_delta hB, hj]
  · simp

theorem rr_gen_mem {m : ℕ} (B : List (Fin m × (Fin m → ℚ))) (l : Fin B.length) :
    B[l.1].2 ∈ rrefSpan B :=
  Submodule.subset_span ⟨B[l.1].1, List.getElem_mem _⟩

theorem rr_mem_gen {m : ℕ} {B : List (Fin m × (Fin m → ℚ))} {x : Fin m × (Fin m → ℚ)}
    (hx : x ∈ B) : x.2 ∈ rrefSpan B :=
  Submodule.subset_span ⟨x.1, hx⟩

theorem rr_sum_mem {m : ℕ} (B : List (Fin m × (Fin m → ℚ))) (a : Fin B.length → ℚ) :
    ∑ l : Fin B.length, a l • B[l.1].2 ∈ rrefSpan B :=
  Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (rr_gen_mem B l)

theorem rr_reduce_eq {m : ℕ} (B : List (Fin m × (Fin m → ℚ))) (c : Fin m → ℚ) :
    rrefReduce B c = c - ∑ l : Fin B.length, c B[l.1].1 • B[l.1].2 := by
  rw [rrefReduce, rr_sum_fin]

/-- Every vector of the span is the combination of the rows given by its pivot values. -/
theorem rr_expand {m : ℕ} {B : List (Fin m × (Fin m → ℚ))} (hB : IsRref B) {v : Fin m → ℚ}
    (hv : v ∈ rrefSpan B) : ∑ l : Fin B.length, v B[l.1].1 • B[l.1].2 = v := by
  let L : (Fin m → ℚ) →ₗ[ℚ] (Fin m → ℚ) :=
    ∑ l : Fin B.length, (LinearMap.proj (R := ℚ) (φ := fun _ : Fin m => ℚ) B[l.1].1).smulRight
      B[l.1].2
  have hL : ∀ w, L w = ∑ l : Fin B.length, w B[l.1].1 • B[l.1].2 := by
    intro w; simp [L]
  have hle : rrefSpan B ≤ LinearMap.ker (LinearMap.id - L) := by
    rw [rrefSpan, Submodule.span_le]
    rintro w ⟨p, hp⟩
    obtain ⟨i, hi, hie⟩ := List.mem_iff_getElem.mp hp
    have hw : w = B[(⟨i, hi⟩ : Fin B.length).1].2 := by simp [hie]
    simp only [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, hL,
      sub_eq_zero]
    rw [hw]
    simp_rw [rr_delta hB ⟨i, hi⟩, ite_smul, one_smul, zero_smul]
    rw [Finset.sum_ite_eq]
    simp
  have := hle hv
  rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, hL, sub_eq_zero] at this
  exact this.symm

theorem rrefReduce_eq_zero_iff {m : ℕ} {B : List (Fin m × (Fin m → ℚ))} (hB : IsRref B)
    (c : Fin m → ℚ) : rrefReduce B c = 0 ↔ c ∈ rrefSpan B := by
  rw [rr_reduce_eq, sub_eq_zero]
  constructor
  · intro h; rw [h]; exact rr_sum_mem B _
  · intro h; exact (rr_expand hB h).symm

theorem rr_reduce_piv {m : ℕ} {B : List (Fin m × (Fin m → ℚ))} (hB : IsRref B)
    (c : Fin m → ℚ) {x : Fin m × (Fin m → ℚ)} (hx : x ∈ B) : rrefReduce B c x.1 = 0 := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
  rw [rr_reduce_eq, Pi.sub_apply, rr_eval hB (fun j => c B[j.1].1) ⟨i, hi⟩, sub_self]

theorem rr_sub_reduce_mem {m : ℕ} (B : List (Fin m × (Fin m → ℚ))) (c : Fin m → ℚ) :
    c - rrefReduce B c ∈ rrefSpan B := by
  rw [rr_reduce_eq, sub_sub_cancel]
  exact rr_sum_mem B _

/-! ### The insertion step -/

theorem rr_mem_new {m : ℕ} {B : List (Fin m × (Fin m → ℚ))} {d : Fin m → ℚ} {p : Fin m}
    {z : Fin m × (Fin m → ℚ)} :
    z ∈ rr_new B d p ↔ z = (p, (d p)⁻¹ • d) ∨
      ∃ x ∈ B, z = (x.1, x.2 - x.2 p • ((d p)⁻¹ • d)) := by
  rw [rr_new, rr_mem_ins, List.mem_map]
  constructor
  · rintro (h | ⟨x, hx, rfl⟩)
    · exact Or.inl h
    · exact Or.inr ⟨x, hx, rfl⟩
  · rintro (h | ⟨x, hx, rfl⟩)
    · exact Or.inl h
    · exact Or.inr ⟨x, hx, rfl⟩

theorem rr_new_isRref {m : ℕ} {B : List (Fin m × (Fin m → ℚ))} (hB : IsRref B)
    {d : Fin m → ℚ} {p : Fin m} (hd0 : ∀ x ∈ B, d x.1 = 0) (hdp : d p ≠ 0)
    (hlt : ∀ i, i < p → d i = 0) : IsRref (rr_new B d p) := by
  set e : Fin m → ℚ := (d p)⁻¹ • d with he
  have hep : e p = 1 := by simp [he, hdp]
  have heq : ∀ x ∈ B, e x.1 = 0 := by intro x hx; simp [he, hd0 x hx]
  have helt : ∀ i, i < p → e i = 0 := by intro i hi; simp [he, hlt i hi]
  have hpne : ∀ x ∈ B, x.1 ≠ p := by
    intro x hx h; exact hdp (h ▸ hd0 x hx)
  obtain ⟨hB1, hB2, hB3, hB4⟩ := hB
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine rr_pairwise_ins _ _ ?_ ?_
    · rw [List.pairwise_map]; exact hB1
    · intro y hy
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
      exact hpne x hx
  · intro z hz
    rcases rr_mem_new.mp hz with rfl | ⟨x, hx, rfl⟩
    · exact hep
    · simp [hB2 x hx, hd0 x hx]
  · intro z hz z' hz' hne
    rcases rr_mem_new.mp hz with rfl | ⟨x, hx, rfl⟩ <;>
      rcases rr_mem_new.mp hz' with rfl | ⟨x', hx', rfl⟩
    · exact absurd rfl hne
    · exact heq x' hx'
    · simp [hdp]
    · simp [hB3 x hx x' hx' hne, hd0 x' hx']
  · intro z hz i hi
    rcases rr_mem_new.mp hz with rfl | ⟨x, hx, rfl⟩
    · exact helt i hi
    · simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      rcases lt_or_gt_of_ne (hpne x hx) with hxp | hxp
      · rw [hB4 x hx i hi, hlt i (lt_trans hi hxp), mul_zero, mul_zero, sub_zero]
      · rw [hB4 x hx i hi, hB4 x hx p hxp, zero_mul, sub_zero]

theorem rr_new_span {m : ℕ} (B : List (Fin m × (Fin m → ℚ))) {d : Fin m → ℚ} {p : Fin m}
    (hdp : d p ≠ 0) : rrefSpan (rr_new B d p) = rrefSpan B ⊔ Submodule.span ℚ {d} := by
  set e : Fin m → ℚ := (d p)⁻¹ • d with he
  have hde : d = d p • e := by simp [he, smul_smul, hdp]
  have he_mem : (p, e) ∈ rr_new B d p := rr_mem_new.mpr (Or.inl rfl)
  have hx_mem : ∀ x ∈ B, (x.1, x.2 - x.2 p • e) ∈ rr_new B d p :=
    fun x hx => rr_mem_new.mpr (Or.inr ⟨x, hx, rfl⟩)
  apply le_antisymm
  · rw [rrefSpan, Submodule.span_le]
    rintro v ⟨q, hq⟩
    rcases rr_mem_new.mp hq with h | ⟨x, hx, h⟩
    · simp only [Prod.mk.injEq] at h
      rw [SetLike.mem_coe, h.2]
      exact Submodule.mem_sup_right (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self d))
    · simp only [Prod.mk.injEq] at h
      rw [SetLike.mem_coe, h.2]
      refine Submodule.sub_mem _ (Submodule.mem_sup_left (rr_mem_gen hx)) ?_
      exact Submodule.smul_mem _ _
        (Submodule.mem_sup_right (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self d)))
  · refine sup_le ?_ ?_
    · rw [rrefSpan, Submodule.span_le]
      rintro v ⟨q, hq⟩
      have h1 : v - v p • e ∈ rrefSpan (rr_new B d p) := rr_mem_gen (hx_mem _ hq)
      have h2 : e ∈ rrefSpan (rr_new B d p) := rr_mem_gen he_mem
      have : v = (v - v p • e) + v p • e := by abel
      rw [SetLike.mem_coe, this]
      exact Submodule.add_mem _ h1 (Submodule.smul_mem _ _ h2)
    · have h := Submodule.smul_mem _ (d p) (rr_mem_gen he_mem)
      rw [← hde] at h
      exact (Submodule.span_singleton_le_iff_mem _ _).mpr h

theorem rr_sup_sub {m : ℕ} (W : Submodule ℚ (Fin m → ℚ)) {s : Fin m → ℚ} (hs : s ∈ W)
    (c : Fin m → ℚ) : W ⊔ Submodule.span ℚ {c - s} = W ⊔ Submodule.span ℚ {c} := by
  apply le_antisymm
  · refine sup_le le_sup_left ?_
    rw [Submodule.span_singleton_le_iff_mem]
    exact Submodule.sub_mem _ (Submodule.mem_sup_right (Submodule.mem_span_singleton_self c))
      (Submodule.mem_sup_left hs)
  · refine sup_le le_sup_left ?_
    rw [Submodule.span_singleton_le_iff_mem]
    have h := Submodule.add_mem (W ⊔ Submodule.span ℚ {c - s})
      (Submodule.mem_sup_right (Submodule.mem_span_singleton_self (c - s))) (Submodule.mem_sup_left hs)
    rwa [sub_add_cancel] at h

theorem isRref_insert {m : ℕ} {B : List (Fin m × (Fin m → ℚ))} (hB : IsRref B)
    (c : Fin m → ℚ) : IsRref (rrefInsert B c) := by
  unfold rrefInsert
  split_ifs with h
  · exact hB
  · exact rr_new_isRref hB (fun x hx => rr_reduce_piv hB c hx) (rr_piv_spec h).1
      (rr_piv_spec h).2

theorem rrefSpan_insert {m : ℕ} {B : List (Fin m × (Fin m → ℚ))} (hB : IsRref B)
    (c : Fin m → ℚ) : rrefSpan (rrefInsert B c) = rrefSpan B ⊔ Submodule.span ℚ {c} := by
  unfold rrefInsert
  split_ifs with h
  · have hc := (rrefReduce_eq_zero_iff hB c).mp h
    exact (sup_eq_left.mpr (Submodule.span_singleton_le_iff_mem _ _ |>.mpr hc)).symm
  · rw [rr_new_span B (rr_piv_spec h).1]
    have hs := rr_sub_reduce_mem B c
    have : rrefReduce B c = c - (c - rrefReduce B c) := by abel
    rw [this, rr_sup_sub _ hs]

theorem rr_foldl {m : ℕ} :
    ∀ (G : List (Fin m → ℚ)) (B : List (Fin m × (Fin m → ℚ))), IsRref B →
      IsRref (G.foldl rrefInsert B) ∧
        rrefSpan (G.foldl rrefInsert B) = rrefSpan B ⊔ Submodule.span ℚ {v | v ∈ G}
  | [], B, hB => by
    refine ⟨hB, ?_⟩
    simp
  | c :: G, B, hB => by
    rw [List.foldl_cons]
    obtain ⟨h1, h2⟩ := rr_foldl G (rrefInsert B c) (isRref_insert hB c)
    refine ⟨h1, ?_⟩
    rw [h2, rrefSpan_insert hB, sup_assoc, ← Submodule.span_union]
    congr 2
    ext v
    simp

theorem isRref_rrefOf {m : ℕ} (G : List (Fin m → ℚ)) : IsRref (rrefOf G) :=
  (rr_foldl G [] isRref_nil).1

theorem rrefSpan_rrefOf {m : ℕ} (G : List (Fin m → ℚ)) :
    rrefSpan (rrefOf G) = Submodule.span ℚ {v | v ∈ G} := by
  rw [rrefOf, (rr_foldl G [] isRref_nil).2]
  simp [rrefSpan]

/-! ### The Cramer bound -/

/-- A rational `q` with `q · b = a`, `b ≠ 0`, has `|num q| ≤ |a|` and `den q ≤ |b|`. -/
theorem rr_rat_bound {q : ℚ} {a b : ℤ} (hb : b ≠ 0) (hq : q * b = a) :
    q.num.natAbs ≤ a.natAbs ∧ q.den ≤ b.natAbs := by
  have hq' : q = Rat.divInt a b := by
    rw [← Rat.intCast_div_eq_divInt, eq_div_iff (by exact_mod_cast hb), hq]
  subst hq'
  constructor
  · rcases eq_or_ne a 0 with rfl | ha
    · simp
    · exact Nat.le_of_dvd (Int.natAbs_pos.mpr ha) (Int.natAbs_dvd_natAbs.mpr (Rat.num_dvd a hb))
  · exact Nat.le_of_dvd (Int.natAbs_pos.mpr hb) (Int.natCast_dvd.mp (Rat.den_dvd a b))

/-- Hadamard-free determinant bound: `|det A| ≤ k!·K^k` for entries bounded by `K`. -/
theorem rr_det_bound {k : ℕ} (A : Matrix (Fin k) (Fin k) ℤ) (K : ℕ)
    (hA : ∀ i j, |A i j| ≤ (K : ℤ)) : A.det.natAbs ≤ k.factorial * K ^ k := by
  have h := Matrix.det_le (abv := AbsoluteValue.abs) (x := (K : ℤ)) hA
  simp only [Fintype.card_fin, nsmul_eq_mul, AbsoluteValue.abs_apply] at h
  have : (A.det.natAbs : ℤ) ≤ ((k.factorial * K ^ k : ℕ) : ℤ) := by
    rw [Int.natCast_natAbs]; push_cast; exact h
  exact_mod_cast this

/-- Some `k` generators have an invertible matrix of pivot values. -/
theorem rr_select {m : ℕ} {B : List (Fin m × (Fin m → ℚ))} (hB : IsRref B)
    {G : Set (Fin m → ℚ)} (hspan : rrefSpan B = Submodule.span ℚ G) :
    ∃ g : Fin B.length → (Fin m → ℚ), (∀ j, g j ∈ G) ∧
      (Matrix.of fun j l : Fin B.length => g j B[l.1].1).det ≠ 0 := by
  let π : (Fin m → ℚ) →ₗ[ℚ] (Fin B.length → ℚ) :=
    LinearMap.funLeft ℚ ℚ (fun l : Fin B.length => B[l.1].1)
  have hπ : ∀ v l, π v l = v B[l.1].1 := fun _ _ => rfl
  have htop : Submodule.span ℚ (π '' G) = ⊤ := by
    rw [← Submodule.map_span, ← hspan, eq_top_iff]
    intro w _
    refine ⟨∑ l, w l • B[l.1].2, rr_sum_mem B w, ?_⟩
    funext l
    rw [hπ]
    exact rr_eval hB w l
  obtain ⟨t, hts, hspt, hli⟩ := exists_linearIndependent ℚ (π '' G)
  have hsp : ⊤ ≤ Submodule.span ℚ (Set.range ((↑) : t → (Fin B.length → ℚ))) := by
    rw [Subtype.range_coe, hspt, htop]
  let bas := Module.Basis.mk hli hsp
  let e := (Pi.basisFun ℚ (Fin B.length)).indexEquiv bas
  have hmem : ∀ j, ∃ g ∈ G, π g = ((e j : t) : Fin B.length → ℚ) := fun j => hts (e j).2
  choose g hgG hgv using hmem
  refine ⟨g, hgG, ?_⟩
  have hrow : (Matrix.of fun j l : Fin B.length => g j B[l.1].1) =
      Matrix.of fun j => ((e j : t) : Fin B.length → ℚ) := by
    ext j l; simp only [Matrix.of_apply]; rw [← hgv j]; rfl
  rw [hrow]
  have hli' : LinearIndependent ℚ
      (Matrix.of fun j => ((e j : t) : Fin B.length → ℚ)).row := hli.comp _ e.injective
  exact ((Matrix.isUnit_iff_isUnit_det _).mp
    (Matrix.linearIndependent_rows_iff_isUnit.mp hli')).ne_zero

/-- Every entry of an echelon basis of a span of integer vectors with entries bounded by `K`
has numerator and denominator at most `k!·K^k`, `k` the number of rows. -/
theorem rref_entry_bound {m : ℕ} {B : List (Fin m × (Fin m → ℚ))} (hB : IsRref B)
    {G : Set (Fin m → ℚ)} (hspan : rrefSpan B = Submodule.span ℚ G) {K : ℕ}
    (hG : ∀ g ∈ G, ∀ i, (g i).den = 1 ∧ |g i| ≤ K) :
    ∀ pb ∈ B, ∀ i, ((pb.2 i).num.natAbs ≤ B.length.factorial * K ^ B.length) ∧
      ((pb.2 i).den ≤ B.length.factorial * K ^ B.length) := by
  obtain ⟨g, hgG, hdet⟩ := rr_select hB hspan
  intro pb hpb c
  obtain ⟨l, hl, rfl⟩ := List.mem_iff_getElem.mp hpb
  have hint : ∀ j i, ((g j i).num : ℚ) = g j i :=
    fun j i => Rat.coe_int_num_of_den_eq_one (hG _ (hgG j) i).1
  have hbd : ∀ j i, |(g j i).num| ≤ (K : ℤ) := by
    intro j i
    have h := (hG _ (hgG j) i).2
    rw [← hint j i] at h
    exact_mod_cast h
  let l0 : Fin B.length := ⟨l, hl⟩
  let AZ : Matrix (Fin B.length) (Fin B.length) ℤ := Matrix.of fun j l' => (g j B[l'.1].1).num
  let NZ : Matrix (Fin B.length) (Fin B.length) ℤ :=
    Matrix.of fun j l' => if l' = l0 then (g j c).num else (g j B[l'.1].1).num
  let A : Matrix (Fin B.length) (Fin B.length) ℚ := Matrix.of fun j l' => g j B[l'.1].1
  let col : Fin B.length → ℚ := fun j => g j c
  have hA : AZ.map (Int.cast : ℤ → ℚ) = A := by
    ext j l'; simp [AZ, A, hint]
  have hN : NZ.map (Int.cast : ℤ → ℚ) = A.updateCol l0 col := by
    ext j l'
    simp only [NZ, A, col, Matrix.map_apply, Matrix.of_apply, Matrix.updateCol_apply]
    split_ifs <;> simp [hint]
  let x : Fin B.length → ℚ := fun l' => B[l'.1].2 c
  have hAx : A.mulVec x = col := by
    funext j
    have hmem : g j ∈ rrefSpan B := hspan ▸ Submodule.subset_span (hgG j)
    have := congr_fun (rr_expand hB hmem) c
    rw [Finset.sum_apply] at this
    simpa [Matrix.mulVec, dotProduct, A, x, col, smul_eq_mul] using this
  have hcr : A.det * x l0 = (A.updateCol l0 col).det := by
    have h1 : A.det • x = Matrix.cramer A col := by
      rw [Matrix.cramer_eq_adjugate_mulVec, ← hAx, Matrix.mulVec_mulVec, Matrix.adjugate_mul,
        Matrix.smul_mulVec, Matrix.one_mulVec]
    have := congr_fun h1 l0
    rwa [Pi.smul_apply, smul_eq_mul, Matrix.cramer_apply] at this
  have hdetA : (AZ.det : ℚ) = A.det := by rw [Int.cast_det, hA]
  have hdetN : (NZ.det : ℚ) = (A.updateCol l0 col).det := by rw [Int.cast_det, hN]
  have hAZ0 : AZ.det ≠ 0 := by
    intro h; apply hdet; rw [← hdetA, h, Int.cast_zero]
  have key : x l0 * (AZ.det : ℚ) = (NZ.det : ℚ) := by
    rw [hdetA, hdetN, mul_comm]; exact hcr
  obtain ⟨h1, h2⟩ := rr_rat_bound hAZ0 key
  have hbA := rr_det_bound AZ K (fun j l' => hbd _ _)
  have hNb : ∀ j l', |NZ j l'| ≤ (K : ℤ) := by
    intro j l'
    simp only [NZ, Matrix.of_apply]
    split_ifs
    · exact hbd _ _
    · exact hbd _ _
  have hbN := rr_det_bound NZ K hNb
  exact ⟨h1.trans hbN, h2.trans hbA⟩

/-- Bit-size form of `rref_entry_bound`: numerators and denominators of the entries have at most
`k·(size k + size K)` bits, `k` the number of rows. -/
theorem rref_entry_size {m : ℕ} {B : List (Fin m × (Fin m → ℚ))} (hB : IsRref B)
    {G : Set (Fin m → ℚ)} (hspan : rrefSpan B = Submodule.span ℚ G) {K : ℕ}
    (hG : ∀ g ∈ G, ∀ i, (g i).den = 1 ∧ |g i| ≤ K) :
    ∀ pb ∈ B, ∀ i, (pb.2 i).num.natAbs.size ≤ B.length * (B.length.size + K.size) ∧
      (pb.2 i).den.size ≤ B.length * (B.length.size + K.size) := by
  intro pb hpb i
  have hk : 0 < B.length := List.length_pos_of_mem hpb
  have hlt : B.length.factorial * K ^ B.length < 2 ^ (B.length * (B.length.size + K.size)) := by
    rw [mul_add, pow_add, pow_mul', pow_mul']
    calc B.length.factorial * K ^ B.length ≤ B.length ^ B.length * K ^ B.length :=
          Nat.mul_le_mul_right _ (Nat.factorial_le_pow _)
      _ < (2 ^ B.length.size) ^ B.length * (2 ^ K.size) ^ B.length := by
          apply Nat.mul_lt_mul_of_lt_of_le
          · exact Nat.pow_lt_pow_left (Nat.lt_size_self _) hk.ne'
          · exact Nat.pow_le_pow_left (Nat.lt_size_self _).le _
          · positivity
  obtain ⟨h1, h2⟩ := rref_entry_bound hB hspan hG pb hpb i
  exact ⟨Nat.size_le.mpr (lt_of_le_of_lt h1 hlt), Nat.size_le.mpr (lt_of_le_of_lt h2 hlt)⟩

end Forest.Est
