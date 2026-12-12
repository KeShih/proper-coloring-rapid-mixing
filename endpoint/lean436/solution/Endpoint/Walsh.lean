import Endpoint.Cubes

/-! # Counting-measure Walsh transforms for orientation cubes -/

open Finset Endpoint.Forest

namespace Endpoint.Walsh

noncomputable section

section Cube

variable {I : Type*} [Fintype I] [DecidableEq I]

def turn (i : I) (x : I → Bool) := Function.update x i (!x i)

omit [Fintype I] in
@[simp] theorem turn_twice (i : I) (x : I → Bool) : turn i (turn i x) = x := by
  simp [turn]

def sign (a b : Bool) : ℝ := if a && b then -1 else 1

/-- A Boolean mask indexes the subset on which the character is odd. -/
def row (T x : I → Bool) : ℝ :=
  (∏ i, sign (T i) (x i)) / Real.sqrt (Fintype.card (I → Bool))

theorem row_comm (T x : I → Bool) : row T x = row x T := by
  unfold row
  congr 1
  exact prod_congr rfl fun i _ => by simp [sign, Bool.and_comm]

theorem row_turn (i : I) (T x : I → Bool) :
    row T (turn i x) = (if T i then -1 else 1) * row T x := by
  unfold row
  rw [← mul_prod_erase _ _ (mem_univ i), ← mul_prod_erase univ
    (fun j => sign (T j) (x j)) (mem_univ i)]
  have h : ∏ j ∈ univ.erase i, sign (T j) (turn i x j) =
      ∏ j ∈ univ.erase i, sign (T j) (x j) :=
    prod_congr rfl fun j hj => by simp [turn, (mem_erase.mp hj).1]
  rw [h, show turn i x i = !x i by simp [turn]]
  cases ht : T i <;> cases hx : x i <;> simp [sign, neg_div]

theorem orthogonal (T U : I → Bool) :
    ∑ x, row T x * row U x = if T = U then 1 else 0 := by
  by_cases h : T = U
  · subst U
    have he (x : I → Bool) : row T x * row T x = 1 / (Fintype.card (I → Bool) : ℝ) := by
      unfold row
      rw [← sq, div_pow, Real.sq_sqrt (by positivity), ← prod_pow]
      simp [sign, apply_ite (fun a : ℝ => a ^ 2)]
    simp [he]
  rw [if_neg h]
  obtain ⟨i, hi⟩ := Function.ne_iff.mp h
  have he (x : I → Bool) : row T (turn i x) * row U (turn i x) = -(row T x * row U x) := by
    rw [row_turn, row_turn]
    cases ht : T i <;> cases hu : U i <;> simp_all
  have e : (∑ x, row T (turn i x) * row U (turn i x)) = ∑ x, row T x * row U x :=
    Equiv.sum_comp (Function.Involutive.toPerm (turn i) (turn_twice i))
      (fun x => row T x * row U x)
  simp_rw [he, sum_neg_distrib] at e
  linarith

theorem inversion (f : (I → Bool) → ℝ) : total row (coeff row f) = f := by
  funext x
  simp only [total, coeff, mul_sum, ← mul_assoc]
  rw [sum_comm]
  have he (y : I → Bool) :
      ∑ T, row T x * row T y = if x = y then 1 else 0 := by
    simpa only [row_comm x, row_comm y] using orthogonal x y
  simp_rw [← sum_mul, he]
  simp

theorem parseval (f : (I → Bool) → ℝ) : ∑ x, (f x) ^ 2 = ∑ T, (coeff row f T) ^ 2 := by
  simpa only [inversion, sq] using (pairing row f (coeff row f)).symm

theorem edge (i : I) (f : (I → Bool) → ℝ) :
    ∑ x, (f x - f (turn i x)) ^ 2 = 4 * ∑ T : I → Bool with T i, (coeff row f T) ^ 2 := by
  rw [parseval (fun x => f x - f (turn i x)), sum_filter, mul_sum]
  refine sum_congr rfl fun T _ => ?_
  have h : ∑ x, row T x * f (turn i x) =
      (if T i then -1 else 1) * coeff row f T := by
    rw [← Equiv.sum_comp (Function.Involutive.toPerm (turn i) (turn_twice i))
      (fun x => row T x * f (turn i x))]
    change ∑ x, row T (turn i x) * f (turn i (turn i x)) = _
    simp only [row_turn, turn_twice, coeff, mul_sum, mul_assoc]
  have he : coeff row (fun x => f x - f (turn i x)) T =
      coeff row f T - (if T i then -1 else 1) * coeff row f T := by
    rw [← h]
    simp only [coeff, mul_sub, sum_sub_distrib]
  rw [he]
  cases ht : T i <;> simp
  ring

/-- The constant character is omitted from the generator. -/
abbrev Mask (I : Type*) [Fintype I] := {T : I → Bool // ∃ i, T i = true}

variable {D : Type*} [DecidableEq D]

def marked (name : I ↪ D) (T : Mask I) : Finset D :=
  (univ.filter fun i => T.val i).map name

theorem named_edge (name : I ↪ D) (d : D) (f : (I → Bool) → ℝ) :
    (∑ i with name i = d, ∑ x, (f x - f (turn i x)) ^ 2) =
      4 * ∑ T : Mask I with d ∈ marked name T, (coeff row f T.val) ^ 2 := by
  by_cases h : ∃ i, name i = d
  · obtain ⟨i, rfl⟩ := h
    have he : (univ.filter fun j => name j = name i) = {i} := by ext; simp
    rw [he, sum_singleton, edge]
    congr 1
    refine sum_bij (fun T hT => ⟨T, i, (mem_filter.mp hT).2⟩) ?_ ?_ ?_ ?_
    · intro T hT
      exact mem_filter.mpr ⟨mem_univ _, mem_map.mpr
        ⟨i, mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hT).2⟩, rfl⟩⟩
    · intro T _ U _ h
      exact congrArg Subtype.val h
    · intro T hT
      obtain ⟨j, hj, e⟩ := mem_map.mp (mem_filter.mp hT).2
      have : j = i := name.injective e
      subst j
      exact ⟨T.val, mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hj).2⟩, rfl⟩
    · exact fun _ _ => rfl
  · have he : (univ.filter fun i => name i = d) = ∅ := by
      ext i
      simp [show name i ≠ d from fun hi => h ⟨i, hi⟩]
    have he' : (univ.filter fun T : Mask I => d ∈ marked name T) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro T hT
      obtain ⟨i, _, hi⟩ := mem_map.mp (mem_filter.mp hT).2
      exact h ⟨i, hi⟩
    rw [he, he', sum_empty, sum_empty, mul_zero]

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- Extension of a row to the ambient state space by summing over its fiber. -/
def extend (lift : (I → Bool) → S) (T : Mask I) (z : S) : ℝ :=
  ∑ x with lift x = z, row T.val x

theorem coeff_extend (lift : (I → Bool) → S) (f : S → ℝ) (T : Mask I) :
    coeff (extend lift) f T = coeff row (fun x => f (lift x)) T.val := by
  unfold coeff extend
  rw [← sum_fiberwise univ lift (fun x => row T.val x * f (lift x))]
  refine sum_congr rfl fun z _ => ?_
  rw [sum_mul]
  exact sum_congr rfl fun x hx => by rw [(mem_filter.mp hx).2]


end Cube

section Cubes

open Endpoint.Pinning ColoringFiveQuarters

variable {V C : Type*} [Fintype V] [DecidableEq V] [DecidableEq C]
  {G : SimpleGraph V} [DecidableRel G.Adj] {L : V → Finset C} {s : Finset V} {σ : V → C}
  (B : OrientationCubes G L s σ)

abbrev Mode := Σ j : B.J, Mask (B.I j)

def rows (k : Mode B) := extend (B.lift k.1) k.2

def trees (k : Mode B) := marked (B.name k.1) k.2

theorem trees_nonempty (k : Mode B) : (trees B k).Nonempty := by
  obtain ⟨i, hi⟩ := k.2.property
  exact ⟨_, mem_map.mpr ⟨i, mem_filter.mpr ⟨mem_univ _, hi⟩, rfl⟩⟩

theorem by_tree (f : (V → C) → ℝ) (d : Finset V) :
    (∑ e ∈ inversions G L s σ with changed s e.1 e.2 = d, (f e.1 - f e.2) ^ 2) =
      4 * ∑ k : Mode B with d ∈ trees B k, (coeff (rows B) (fun t => f t.val) k) ^ 2 := by
  rw [B.energy, sum_filter (fun k : Mode B => d ∈ trees B k), Fintype.sum_sigma, mul_sum]
  refine sum_congr rfl fun j _ => ?_
  refine (named_edge (B.name j) d (fun x => f (B.lift j x).val)).trans ?_
  rw [sum_filter]
  congr 1
  refine sum_congr rfl fun T _ => ?_
  change (if d ∈ marked (B.name j) T then _ else _) =
      (if d ∈ marked (B.name j) T then
        (coeff (extend (B.lift j)) (fun t => f t.val) T) ^ 2 else 0)
  rw [coeff_extend]

/-- The mode mass is the minimum spare of its marked trees. -/
def weight (k : Mode B) : ℝ :=
  (trees B k).inf' (trees_nonempty B k) (fun d => ∑ i ∈ d, spare G L s σ i)

private theorem reindex {S K K' : Type*} [Fintype S] [Fintype K] [Fintype K']
    (e : K' ≃ K) {ψ : K → S → ℝ} {a : K → ℝ} (h : SpareCurvature ψ a) :
    SpareCurvature (ψ ∘ e) (a ∘ e) := by
  intro f
  have ht : total (ψ ∘ e) (slow (ψ ∘ e) (a ∘ e) f) = total ψ (slow ψ a f) := by
    funext i
    exact Equiv.sum_comp e (fun k => ψ k i * slow ψ a f k)
  have hc : cost (a ∘ e) (slow (ψ ∘ e) (a ∘ e) f) = cost a (slow ψ a f) :=
    Equiv.sum_comp e (fun k => a k * (slow ψ a f k) ^ 2)
  rw [ht, hc]
  exact h f

/-- For these concrete Walsh rows the remaining analytic input is (2)
at spare masses. -/
theorem walshCurvature_of_cubes
    (h : ∀ (s : Finset V) (σ : V → C), σ ∈ Ω G L →
      ∃ B : OrientationCubes G L s σ, SpareCurvature (rows B) (weight B)) :
    WalshCurvature G L := by
  intro s σ hσ
  obtain ⟨A, hA⟩ := h s σ hσ
  let w := fun d : Finset V => ∑ i ∈ d, spare G L s σ i
  let e := (Fintype.equivFin (Mode A)).symm
  have hw (k : Mode A) : ∃ d ∈ trees A k, weight A k = w d :=
    exists_mem_eq_inf' (trees_nonempty A k) w
  choose c hc he using hw
  refine ⟨_, rows A ∘ e, trees A ∘ e, c ∘ e, ?_, ?_, ?_, ?_⟩
  · intro k
    refine ⟨hc (e k), fun d hd => ?_⟩
    change w (c (e k)) ≤ w d
    rw [← he]
    exact inf'_le w hd
  · intro k
    obtain ⟨i, _, hi⟩ := mem_map.mp (hc (e k))
    change (c (e k)).Nonempty
    rw [← hi]
    exact A.nonempty _ _
  · intro f d
    rw [by_tree A f d, sum_filter, sum_filter]
    congr 1
    exact (Equiv.sum_comp e (fun k => if d ∈ trees A k then
      (coeff (rows A) (fun x => f x.val) k) ^ 2 else 0)).symm
  · have hweight : w ∘ (c ∘ e) = weight A ∘ e := funext fun k => (he (e k)).symm
    change SpareCurvature (rows A ∘ e) (w ∘ (c ∘ e))
    rw [hweight]
    exact reindex e hA


end Cubes


end

end Endpoint.Walsh
