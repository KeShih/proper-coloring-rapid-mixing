import Proofs.EstDecide
import Proofs.EstRref

set_option autoImplicit false
noncomputable section
open scoped Classical
namespace Forest.Est
open Forest.Estimator

/-!
# Est: the decision criterion as a layered echelon-basis computation

Section `sec:repair` of `paper/v4/main.tex` ("Choosing the walks").

* `flatRow`: an augmented row `(a, c) ∈ ℚ^n × ℚ` as one vector of `ℚ^{n+1}` (column `i` at
  `Fin.castSucc i`, the right side at `Fin.last n`); `flatRow_swap`: the column exchange
  `swapRow a b` is the transposition of the coordinates `a`, `b` of the flattened row.
* `layerBasis`: echelon bases of the row spans `W_ℓ(v)` of all vertices, computed layer by
  layer by `rowSpan_succ`: the basis of `W_{ℓ+1}(v)` is the echelon basis (`rrefOf`) of the
  trivial row of `v` and of the column-exchanged basis vectors of `W_ℓ(v₁)` for the
  neighbours `v₁ ∈ C` of `v` (in increasing order).
* `layerBasis_isRref`, `layerBasis_span`: the result is an echelon basis of `W_ℓ(v)`.
* `colorable_iff_layer`, `failed_iff_layer`: the decision criterion (`colorable_iff_eval`,
  `failed_iff_eval`) tested on the finitely many basis vectors.
* `layerBasis_entry_bound`: all entries have numerator and denominator at most
  `(n+1)!·(2^(M+1))^(n+1)`, `M` a bound on the colors of the lists on `C`.
-/

/-! ## Flattening augmented rows -/

/-- An augmented row `(a, c)` as one vector of length `n + 1`: column `i` at `Fin.castSucc i`,
the right side at `Fin.last n`. -/
def flatRow {n : ℕ} : ((Fin n → ℚ) × ℚ) ≃ₗ[ℚ] (Fin (n + 1) → ℚ) where
  toFun p := Fin.snoc (α := fun _ => ℚ) p.1 p.2
  invFun f := (fun i => f (Fin.castSucc i), f (Fin.last n))
  map_add' p q := by
    funext k
    refine Fin.lastCases ?_ (fun i => ?_) k
    · simp only [Fin.snoc_last, Prod.snd_add, Pi.add_apply]
    · simp only [Fin.snoc_castSucc, Prod.fst_add, Pi.add_apply]
  map_smul' c p := by
    funext k
    refine Fin.lastCases ?_ (fun i => ?_) k
    · simp only [Fin.snoc_last, Prod.smul_snd, Pi.smul_apply, RingHom.id_apply]
    · simp only [Fin.snoc_castSucc, Prod.smul_fst, Pi.smul_apply, RingHom.id_apply]
  left_inv p := by
    simp only [Fin.snoc_castSucc, Fin.snoc_last]
  right_inv f := by
    funext k
    refine Fin.lastCases ?_ (fun i => ?_) k
    · simp only [Fin.snoc_last]
    · simp only [Fin.snoc_castSucc]

theorem da_flatRow_castSucc {n : ℕ} (p : (Fin n → ℚ) × ℚ) (i : Fin n) :
    flatRow p (Fin.castSucc i) = p.1 i :=
  Fin.snoc_castSucc (α := fun _ => ℚ) _ _ _

theorem da_flatRow_last {n : ℕ} (p : (Fin n → ℚ) × ℚ) : flatRow p (Fin.last n) = p.2 :=
  Fin.snoc_last (α := fun _ => ℚ) _ _

theorem da_flatRow_symm_apply {n : ℕ} (f : Fin (n + 1) → ℚ) :
    flatRow.symm f = (fun i => f (Fin.castSucc i), f (Fin.last n)) := rfl

/-- **Column exchange on flattened rows.** Exchanging the token columns `a`, `b` of a row is the
transposition of the coordinates `castSucc a`, `castSucc b` of its flattening. -/
theorem flatRow_swap {n : ℕ} (a b : Fin n) (p : (Fin n → ℚ) × ℚ) :
    flatRow (swapRow a b p) =
      fun k => flatRow p (Equiv.swap (Fin.castSucc a) (Fin.castSucc b) k) := by
  funext k
  refine Fin.lastCases ?_ (fun i => ?_) k
  · rw [Equiv.swap_apply_of_ne_of_ne (Fin.castSucc_lt_last a).ne'
      (Fin.castSucc_lt_last b).ne', da_flatRow_last, da_flatRow_last, de_swapRow_apply]
  · rw [Function.Injective.swap_apply (Fin.castSucc_injective n), da_flatRow_castSucc,
      da_flatRow_castSucc, de_swapRow_apply]

/-- The update step of `layerBasis` on flattened vectors is a coordinate transposition. -/
theorem da_flatRow_swap_symm {n : ℕ} (a b : Fin n) (x : Fin (n + 1) → ℚ) :
    flatRow (swapRow a b (flatRow.symm x)) =
      fun k => x (Equiv.swap (Fin.castSucc a) (Fin.castSucc b) k) := by
  rw [flatRow_swap, LinearEquiv.apply_symm_apply]

/-! ## The layered computation -/

/-- Echelon bases of `W_ℓ(v)` for every vertex `v`, layer by layer. -/
def layerBasis {n : ℕ} (nb : Fin n → Finset (Fin n)) (Lst : Fin n → Finset ℕ)
    (C : Finset (Fin n)) : ℕ → Fin n → List (Fin (n + 1) × (Fin (n + 1) → ℚ))
  | 0, v => rrefOf [flatRow (rowOf nb Lst v [])]
  | ℓ + 1, v => rrefOf (flatRow (rowOf nb Lst v []) ::
      (((nb v).filter (· ∈ C)).sort (· ≤ ·)).flatMap
        (fun v₁ => (layerBasis nb Lst C ℓ v₁).map
          (fun pb => flatRow (swapRow v v₁ (flatRow.symm pb.2)))))

theorem da_layerBasis_zero {n : ℕ} (nb : Fin n → Finset (Fin n)) (Lst : Fin n → Finset ℕ)
    (C : Finset (Fin n)) (v : Fin n) :
    layerBasis nb Lst C 0 v = rrefOf [flatRow (rowOf nb Lst v [])] := by
  rw [layerBasis]

theorem da_layerBasis_succ {n : ℕ} (nb : Fin n → Finset (Fin n)) (Lst : Fin n → Finset ℕ)
    (C : Finset (Fin n)) (ℓ : ℕ) (v : Fin n) :
    layerBasis nb Lst C (ℓ + 1) v = rrefOf (flatRow (rowOf nb Lst v []) ::
      (((nb v).filter (· ∈ C)).sort (· ≤ ·)).flatMap
        (fun v₁ => (layerBasis nb Lst C ℓ v₁).map
          (fun pb => flatRow (swapRow v v₁ (flatRow.symm pb.2))))) := by
  rw [layerBasis]

/-- The recursion of `layerBasis` with the column exchange written as a coordinate
transposition of the vectors of `ℚ^{n+1}`. -/
theorem da_layerBasis_succ_perm {n : ℕ} (nb : Fin n → Finset (Fin n)) (Lst : Fin n → Finset ℕ)
    (C : Finset (Fin n)) (ℓ : ℕ) (v : Fin n) :
    layerBasis nb Lst C (ℓ + 1) v = rrefOf (flatRow (rowOf nb Lst v []) ::
      (((nb v).filter (· ∈ C)).sort (· ≤ ·)).flatMap
        (fun v₁ => (layerBasis nb Lst C ℓ v₁).map
          (fun pb k => pb.2 (Equiv.swap (Fin.castSucc v) (Fin.castSucc v₁) k)))) := by
  rw [da_layerBasis_succ]
  simp only [da_flatRow_swap_symm]

/-- Every output of `layerBasis` is an echelon basis. -/
theorem layerBasis_isRref {n : ℕ} (nb : Fin n → Finset (Fin n)) (Lst : Fin n → Finset ℕ)
    (C : Finset (Fin n)) (ℓ : ℕ) (v : Fin n) : IsRref (layerBasis nb Lst C ℓ v) := by
  cases ℓ with
  | zero => rw [da_layerBasis_zero]; exact isRref_rrefOf _
  | succ ℓ => rw [da_layerBasis_succ]; exact isRref_rrefOf _

/-- Every layer has at most `n + 1` vectors. -/
theorem da_layerBasis_length_le {n : ℕ} (nb : Fin n → Finset (Fin n)) (Lst : Fin n → Finset ℕ)
    (C : Finset (Fin n)) (ℓ : ℕ) (v : Fin n) : (layerBasis nb Lst C ℓ v).length ≤ n + 1 := by
  simpa using length_le (layerBasis_isRref nb Lst C ℓ v)

/-- The span of the images of the basis vectors of a list under a linear map. -/
theorem da_span_map_list {m : ℕ} (B : List (Fin m × (Fin m → ℚ)))
    (T : (Fin m → ℚ) →ₗ[ℚ] (Fin m → ℚ)) :
    Submodule.span ℚ {x | x ∈ B.map (fun pb => T pb.2)} = (rrefSpan B).map T := by
  rw [rrefSpan, Submodule.map_span]
  congr 1
  ext x
  simp only [Set.mem_ofPred_eq, List.mem_map, Set.mem_image]
  constructor
  · rintro ⟨pb, hpb, rfl⟩
    exact ⟨pb.2, ⟨pb.1, hpb⟩, rfl⟩
  · rintro ⟨w, ⟨p, hp⟩, rfl⟩
    exact ⟨(p, w), hp, rfl⟩

/-- The column exchange, conjugated to the flattened rows. -/
def da_swapT {n : ℕ} (a b : Fin n) : (Fin (n + 1) → ℚ) →ₗ[ℚ] (Fin (n + 1) → ℚ) :=
  flatRow.toLinearMap ∘ₗ swapRow a b ∘ₗ flatRow.symm.toLinearMap

theorem da_swapT_comp {n : ℕ} (a b : Fin n) :
    da_swapT a b ∘ₗ flatRow.toLinearMap = flatRow.toLinearMap ∘ₗ swapRow a b := by
  apply LinearMap.ext
  intro p
  simp [da_swapT]

/-- **The layered computation is correct**: `layerBasis … ℓ v` spans the (flattened) row span
of the walks from `v` with at most `ℓ` steps inside `C`. -/
theorem layerBasis_span {n : ℕ} (nb : Fin n → Finset (Fin n)) (Lst : Fin n → Finset ℕ)
    (C : Finset (Fin n)) (ℓ : ℕ) (v : Fin n) :
    rrefSpan (layerBasis nb Lst C ℓ v) = (rowSpan nb Lst C v ℓ).map flatRow.toLinearMap := by
  induction ℓ generalizing v with
  | zero =>
    rw [da_layerBasis_zero, rrefSpan_rrefOf, rowSpan_zero, Submodule.map_span,
      Set.image_singleton]
    congr 1
    ext x
    simp
  | succ ℓ ih =>
    rw [da_layerBasis_succ, rrefSpan_rrefOf, rowSpan_succ, Submodule.map_sup, Submodule.map_span,
      Set.image_singleton]
    have hset : {x | x ∈ flatRow (rowOf nb Lst v []) ::
        (((nb v).filter (· ∈ C)).sort (· ≤ ·)).flatMap
          (fun v₁ => (layerBasis nb Lst C ℓ v₁).map
            (fun pb => flatRow (swapRow v v₁ (flatRow.symm pb.2))))} =
        insert (flatRow (rowOf nb Lst v []))
          (⋃ v₁ ∈ (nb v).filter (· ∈ C),
            {x | x ∈ (layerBasis nb Lst C ℓ v₁).map (fun pb => da_swapT v v₁ pb.2)}) := by
      ext x
      simp only [Set.mem_ofPred_eq, List.mem_cons, Set.mem_insert_iff, Set.mem_iUnion,
        List.mem_flatMap, Finset.mem_sort, exists_prop]
      rfl
    rw [hset, Submodule.span_insert, Submodule.span_iUnion₂]
    congr 1
    simp_rw [Submodule.map_iSup]
    refine iSup_congr fun v₁ => iSup_congr fun _ => ?_
    rw [da_span_map_list, ih, ← Submodule.map_comp, ← Submodule.map_comp, da_swapT_comp]

/-! ## The decision criterion on the basis vectors -/

/-- A linear functional is nonzero somewhere on a subspace iff it is nonzero on some vector of
an echelon basis of its flattening. -/
theorem da_exists_basis_iff {n : ℕ} {B : List (Fin (n + 1) × (Fin (n + 1) → ℚ))}
    {W : Submodule ℚ ((Fin n → ℚ) × ℚ)} (hB : rrefSpan B = W.map flatRow.toLinearMap)
    (φ : ((Fin n → ℚ) × ℚ) →ₗ[ℚ] ℚ) :
    (∃ b ∈ W, φ b ≠ 0) ↔ ∃ pb ∈ B, φ (flatRow.symm pb.2) ≠ 0 := by
  constructor
  · rintro ⟨b, hb, hφ⟩
    by_contra hcon
    apply hφ
    have hmem : flatRow b ∈ rrefSpan B := hB ▸ Submodule.mem_map_of_mem hb
    rw [rrefSpan] at hmem
    have h0 := eval_eq_zero_of_mem_span (φ ∘ₗ flatRow.symm.toLinearMap)
      (s := {w | ∃ p, (p, w) ∈ B}) ?_ hmem
    · simpa using h0
    · rintro w ⟨p, hp⟩
      by_contra hne
      exact hcon ⟨(p, w), hp, hne⟩
  · rintro ⟨pb, hpb, hφ⟩
    have hmem : pb.2 ∈ W.map flatRow.toLinearMap := hB ▸ rr_mem_gen hpb
    obtain ⟨b, hb, hbe⟩ := Submodule.mem_map.mp hmem
    refine ⟨b, hb, ?_⟩
    rw [← hbe] at hφ
    simpa using hφ

/-- **Corollary `count:family`, algorithmic decision.** Let `X` be a proper list coloring of `C`
off the blank `r`.  Then `C` has a proper list coloring iff some vector of the echelon basis
`layerBasis … (|C| - 1) r` does not vanish on `X`. -/
theorem colorable_iff_layer {n : ℕ} {nb : Fin n → Finset (Fin n)} {Lst : Fin n → Finset ℕ}
    {C : Finset (Fin n)} (hsym : ∀ i j, j ∈ nb i → i ∈ nb j) (hirr : ∀ i, i ∉ nb i)
    (hcard : ∀ v ∈ C, (nb v).card ≤ (Lst v).card) (hclos : ∀ v ∈ C, nb v ⊆ C)
    {r : Fin n} (hr : r ∈ C) {X : Fin n → ℕ} (hX : OffProper nb Lst C X r) :
    (∃ y : Fin n → ℕ, (∀ v ∈ C, y v ∈ Lst v) ∧ ∀ v ∈ C, ∀ j ∈ nb v, y v ≠ y j) ↔
      ∃ pb ∈ layerBasis nb Lst C (C.card - 1) r, evalX X (flatRow.symm pb.2) ≠ 0 := by
  rw [colorable_iff_eval hsym hirr hcard hclos hr hX]
  exact da_exists_basis_iff (layerBasis_span nb Lst C (C.card - 1) r) (evalX X)

/-- **A hard component is failed iff the computed echelon basis vanishes on a one-blank
coloring.** -/
theorem failed_iff_layer (s : Estimator.Setup) (hvalid : s.g.valid) (hη0 : 0 < s.η)
    (hη1 : s.η < 1) {C : Finset (Fin s.g.n)} (hC : C ∈ components Finset.univ s.hardEdges)
    {r : Fin s.g.n} (hr : r ∈ C) {X : Fin s.g.n → ℕ} (hX : OffProper (hardNbr s) s.g.L C X r) :
    C ∈ s.failed ↔
      ∀ pb ∈ layerBasis (hardNbr s) s.g.L C (C.card - 1) r, evalX X (flatRow.symm pb.2) = 0 := by
  rw [failed_iff_eval s hvalid hη0 hη1 hC hr hX]
  have h := da_exists_basis_iff (layerBasis_span (hardNbr s) s.g.L C (C.card - 1) r) (evalX X)
  constructor
  · intro hall pb hpb
    by_contra hne
    obtain ⟨b, hb, hbX⟩ := h.mpr ⟨pb, hpb, hne⟩
    exact hbX (hall b hb)
  · intro hall b hb
    by_contra hne
    obtain ⟨pb, hpb, hpbX⟩ := h.mp ⟨b, hb, hne⟩
    exact hpbX (hall pb hpb)

/-! ## Size of the entries -/

theorem da_sum_two_pow_lt (m : ℕ) : ∑ a ∈ Finset.range m, 2 ^ a < 2 ^ m := by
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, pow_succ]; omega

/-- The flattened rows of walks inside `C` from a vertex of `C` are integer vectors with entries
bounded by `2^(M+1)`. -/
theorem da_flatRow_rowOf_bound {n : ℕ} (nb : Fin n → Finset (Fin n)) (Lst : Fin n → Finset ℕ)
    {C : Finset (Fin n)} (M : ℕ) (hM : ∀ v ∈ C, ∀ a ∈ Lst v, a ≤ M) {v : Fin n} (hv : v ∈ C)
    {l : List (Fin n)} (hl : ∀ x ∈ l, x ∈ C) (k : Fin (n + 1)) :
    (flatRow (rowOf nb Lst v l) k).den = 1 ∧
      |flatRow (rowOf nb Lst v l) k| ≤ ((2 ^ (M + 1) : ℕ) : ℚ) := by
  have hK : (1 : ℚ) ≤ ((2 ^ (M + 1) : ℕ) : ℚ) := by exact_mod_cast Nat.one_le_two_pow
  refine Fin.lastCases ?_ (fun i => ?_) k
  · rw [da_flatRow_last]
    have hw : wend v l ∈ C := wend_mem hv hl
    have hsum : (∑ a ∈ Lst (wend v l), (2 : ℚ) ^ a) =
        ((∑ a ∈ Lst (wend v l), 2 ^ a : ℕ) : ℚ) := by push_cast; rfl
    have hlt : ∑ a ∈ Lst (wend v l), 2 ^ a < 2 ^ (M + 1) :=
      lt_of_le_of_lt (Finset.sum_le_sum_of_subset fun a ha =>
        Finset.mem_range.mpr (Nat.lt_succ_of_le (hM _ hw a ha))) (da_sum_two_pow_lt (M + 1))
    simp only [rowOf]
    rw [hsum]
    refine ⟨?_, ?_⟩
    · rw [show -((∑ a ∈ Lst (wend v l), 2 ^ a : ℕ) : ℚ) =
          ((-((∑ a ∈ Lst (wend v l), 2 ^ a : ℕ) : ℤ) : ℤ) : ℚ) by push_cast; rfl]
      exact Rat.den_intCast _
    · rw [abs_neg, Nat.abs_cast]
      exact_mod_cast hlt.le
  · rw [da_flatRow_castSucc]
    simp only [rowOf]
    split_ifs
    · exact ⟨rfl, by rw [abs_one]; exact hK⟩
    · exact ⟨rfl, by rw [abs_zero]; positivity⟩

/-- **Size bound for the machine.**  If every color of the lists on `C` is at most `M`, every
entry of `layerBasis … ℓ v` (`v ∈ C`) has numerator and denominator at most
`(n+1)!·(2^(M+1))^(n+1)`. -/
theorem layerBasis_entry_bound {n : ℕ} (nb : Fin n → Finset (Fin n)) (Lst : Fin n → Finset ℕ)
    (C : Finset (Fin n)) (ℓ : ℕ) {v : Fin n} (M : ℕ) (hM : ∀ v ∈ C, ∀ a ∈ Lst v, a ≤ M)
    (hv : v ∈ C) :
    ∀ pb ∈ layerBasis nb Lst C ℓ v, ∀ i,
      (pb.2 i).num.natAbs ≤ (n + 1).factorial * (2 ^ (M + 1)) ^ (n + 1) ∧
      (pb.2 i).den ≤ (n + 1).factorial * (2 ^ (M + 1)) ^ (n + 1) := by
  set B := layerBasis nb Lst C ℓ v with hBdef
  have hB : IsRref B := layerBasis_isRref nb Lst C ℓ v
  set G : Set (Fin (n + 1) → ℚ) := flatRow.toLinearMap ''
    (((walksFrom nb C v ℓ).image (rowOf nb Lst v) : Finset _) : Set ((Fin n → ℚ) × ℚ)) with hG
  have hspan : rrefSpan B = Submodule.span ℚ G := by
    rw [hBdef, layerBasis_span, rowSpan, Submodule.map_span]
  have hGb : ∀ g ∈ G, ∀ i, (g i).den = 1 ∧ |g i| ≤ ((2 ^ (M + 1) : ℕ) : ℚ) := by
    rintro g ⟨p, hp, rfl⟩ i
    obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hp)
    exact da_flatRow_rowOf_bound nb Lst M hM hv (mem_walksFrom.mp hl).2.1 i
  have hlen : B.length ≤ n + 1 := da_layerBasis_length_le nb Lst C ℓ v
  have hmono : B.length.factorial * (2 ^ (M + 1)) ^ B.length ≤
      (n + 1).factorial * (2 ^ (M + 1)) ^ (n + 1) :=
    Nat.mul_le_mul (Nat.factorial_le hlen) (Nat.pow_le_pow_right (by positivity) hlen)
  intro pb hpb i
  obtain ⟨h1, h2⟩ := rref_entry_bound hB hspan hGb pb hpb i
  exact ⟨h1.trans hmono, h2.trans hmono⟩

end Forest.Est
