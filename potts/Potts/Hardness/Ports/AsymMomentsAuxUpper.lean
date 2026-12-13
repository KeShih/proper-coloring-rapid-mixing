import Potts.Hardness.Ports.AsymMomentsAuxCount
import Potts.Hardness.Ports.AsymMomentsAuxStirling

/-!
# The core type bound (01 (3), upper half) and the second moment

`typeSum_le`: for any finite alphabet `ι`, nonnegative table `T` and predicate `P` on
empirical tables, if `Φ_T ≤ c` on allowed tables satisfying `P`, then the `T`-weight of the
triples `(σ, X, Y)` whose edge table satisfies `P` is at most `(nΔ)! · C n^k · e^{n c}`.

Proof: group `σ` by its edge-count table `N` (at most `(nΔ+1)^{|ι|²}` values); for each `N`
the number of triples is at most `n!² ∏(ΔA)! ∏(ΔD)! / (∏A! ∏D! ∏N!)` (exact counts of
`AsymMomentsAuxCount`), and `type_upper` turns this into `(nΔ)! poly(n) e^{n Φ_T(N/nΔ)}`.
This is the statement left as `ConcAudit.typeSum_le` (the far part of the two-replica
concentration), proved here once; the second moment is the case `P = True`, `T = K ⊗ K`.
-/

open Finset Real Filter Topology
open scoped Classical

namespace Potts.Hardness.Ports.AsymMoments

open Potts.Hardness Potts.Hardness.Ports

noncomputable section

set_option linter.unusedSectionVars false

variable {S ι κ : Type*} [Fintype S] [Fintype ι] [Fintype κ]
  [DecidableEq S] [DecidableEq ι] [DecidableEq κ]

theorem prod_comp_card {X : Type*} [Fintype X] (g : S → X) (h : X → ℝ) :
    ∏ s, h (g s) = ∏ x, h x ^ #{s | g s = x} := by
  rw [← Finset.prod_fiberwise' univ g h]
  exact Finset.prod_congr rfl fun x _ => Finset.prod_const _

/-- `∏_s T(f s, c s) = ∏_{ab} T_ab^{N_ab}` with `N` the joint counts. -/
theorem prod_eq_prod_pow_jc (T : ι → κ → ℝ) (f : S → ι) (c : S → κ) :
    ∏ s, T (f s) (c s) = ∏ a, ∏ b, T a b ^ jc f c a b := by
  have h := prod_comp_card (fun s => (f s, c s)) (fun p : ι × κ => T p.1 p.2)
  simp only at h
  rw [h, Fintype.prod_prod_type]
  refine Finset.prod_congr rfl fun a _ => Finset.prod_congr rfl fun b _ => ?_
  congr 1
  unfold jc
  exact Finset.card_equiv (Equiv.refl _) fun s => by simp [Prod.ext_iff]

/-- The empirical table is the normalized count table. -/
theorem edgeTable_eq_Qt {n d : ℕ} (σ : Cfg n (d + 1)) (X Y : Fin n → ι) :
    edgeTable σ X Y = Qt n d (jc (fun s : Fin n × Fin (d + 1) => X s.1)
      ((fun s : Fin n × Fin (d + 1) => Y s.1) ∘ ⇑σ)) := by
  funext a b
  simp only [edgeTable, Qt, jc, Function.comp_apply]
  congr 2
  all_goals exact Finset.card_equiv (Equiv.refl _) fun _ => by simp

theorem sum_ite_mem_and_eq {α β : Type*} [Fintype α] [Fintype β] (s : Finset α)
    (t : Finset β) (K : ℕ) :
    ∑ x, ∑ y, (if x ∈ s ∧ y ∈ t then K else 0) = #s * (#t * K) := by
  have h1 : ∀ x, ∑ y, (if x ∈ s ∧ y ∈ t then K else 0) = if x ∈ s then #t * K else 0 := by
    intro x
    by_cases hx : x ∈ s
    · simp only [hx, true_and, if_true]
      rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, Finset.filter_univ_mem]
    · simp [hx]
  simp_rw [h1]
  rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, Finset.filter_univ_mem]

/-- **Counting part of the type bound** (in `ℕ`). -/
theorem tot_mul_le {n Δ : ℕ} (hΔ : 0 < Δ) (N : ι → κ → ℕ) (A : ι → ℕ) (D : κ → ℕ)
    (hrow : ∀ a, ∑ b, N a b = Δ * A a) (hcol : ∀ b, ∑ a, N a b = Δ * D b) :
    (∑ X : Fin n → ι, ∑ Y : Fin n → κ,
        #{σ : Cfg n Δ | jc (fun s : Fin n × Fin Δ => X s.1)
          ((fun s : Fin n × Fin Δ => Y s.1) ∘ ⇑σ) = N}) * ∏ a, ∏ b, (N a b).factorial ≤
      #{X : Fin n → ι | ∀ a, #{v | X v = a} = A a} *
        (#{Y : Fin n → κ | ∀ b, #{v | Y v = b} = D b} *
          ((∏ a, (Δ * A a).factorial) * ∏ b, (Δ * D b).factorial)) := by
  rw [← sum_ite_mem_and_eq ((univ : Finset (Fin n → ι)).filter
    fun X => ∀ a, #{v | X v = a} = A a) ((univ : Finset (Fin n → κ)).filter
    fun Y => ∀ b, #{v | Y v = b} = D b), Finset.sum_mul]
  refine Finset.sum_le_sum fun X _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun Y _ => ?_
  set F := (univ : Finset (Cfg n Δ)).filter fun σ : Cfg n Δ =>
    jc (fun s : Fin n × Fin Δ => X s.1) ((fun s : Fin n × Fin Δ => Y s.1) ∘ ⇑σ) = N
  rcases F.eq_empty_or_nonempty with he | ⟨σ₀, hσ₀⟩
  · rw [he]; simp
  have hσ₀' := (Finset.mem_filter.1 hσ₀).2
  have hX : ∀ a, #{v | X v = a} = A a := by
    intro a
    have h1 := sum_jc_right (fun s : Fin n × Fin Δ => X s.1)
      ((fun s : Fin n × Fin Δ => Y s.1) ∘ ⇑σ₀) a
    rw [hσ₀', hrow a, card_stubs] at h1
    exact (Nat.eq_of_mul_eq_mul_left hΔ h1).symm
  have hY : ∀ b, #{v | Y v = b} = D b := by
    intro b
    have h1 := sum_jc_left (fun s : Fin n × Fin Δ => X s.1)
      ((fun s : Fin n × Fin Δ => Y s.1) ∘ ⇑σ₀) b
    rw [hσ₀', hcol b, card_fiber_comp_perm (fun s : Fin n × Fin Δ => Y s.1) σ₀ b,
      card_stubs] at h1
    exact (Nat.eq_of_mul_eq_mul_left hΔ h1).symm
  rw [if_pos ⟨Finset.mem_filter.2 ⟨mem_univ _, hX⟩, Finset.mem_filter.2 ⟨mem_univ _, hY⟩⟩]
  have h := card_cfg_table_le (fun s : Fin n × Fin Δ => X s.1) (fun s : Fin n × Fin Δ => Y s.1) N
  have e1 : ∀ a, #{s : Fin n × Fin Δ | X s.1 = a} = Δ * A a := fun a => by
    rw [card_stubs, hX]
  have e2 : ∀ b, #{s : Fin n × Fin Δ | Y s.1 = b} = Δ * D b := fun b => by
    rw [card_stubs, hY]
  simp only [e1, e2] at h
  exact h

/-- **The per-table bound**: the weight of all triples with count table `N`. -/
theorem typeTerm_le (T : ι → ι → ℝ) (hT : ∀ i j, 0 ≤ T i j) (d : ℕ)
    (P : (ι → ι → ℝ) → Prop) (c : ℝ) (hc : ∀ Q, Allowed T Q → P Q → Phi T Q d ≤ c)
    (n : ℕ) (hn : 0 < n) (N : ι → ι → ℕ) :
    (if P (Qt n d N) then ∏ a, ∏ b, T a b ^ N a b else 0) *
        ((∑ X : Fin n → ι, ∑ Y : Fin n → ι,
          #{σ : Cfg n (d + 1) | jc (fun s : Fin n × Fin (d + 1) => X s.1)
            ((fun s : Fin n × Fin (d + 1) => Y s.1) ∘ ⇑σ) = N} : ℕ) : ℝ) ≤
      (Real.exp 1 * (((n * (d + 1) : ℕ) : ℝ) + 1)) ^ (2 + Fintype.card ι + Fintype.card ι) *
        ((n * (d + 1)).factorial : ℝ) * Real.exp (n * c) := by
  set Tot := ∑ X : Fin n → ι, ∑ Y : Fin n → ι,
    #{σ : Cfg n (d + 1) | jc (fun s : Fin n × Fin (d + 1) => X s.1)
      ((fun s : Fin n × Fin (d + 1) => Y s.1) ∘ ⇑σ) = N}
  have hRHS : 0 ≤ (Real.exp 1 * (((n * (d + 1) : ℕ) : ℝ) + 1)) ^
      (2 + Fintype.card ι + Fintype.card ι) *
      ((n * (d + 1)).factorial : ℝ) * Real.exp (n * c) := by positivity
  by_cases hP : P (Qt n d N)
  swap
  · rw [if_neg hP, zero_mul]; exact hRHS
  rw [if_pos hP]
  by_cases hTN : ∏ a, ∏ b, T a b ^ N a b = 0
  · rw [hTN, zero_mul]; exact hRHS
  have hsupp : ∀ a b, 0 < N a b → 0 < T a b := by
    intro a b hab
    rcases (hT a b).eq_or_lt with h0 | h0
    · exfalso; apply hTN
      exact Finset.prod_eq_zero (mem_univ a) (Finset.prod_eq_zero (mem_univ b)
        (by rw [← h0]; exact zero_pow hab.ne'))
    · exact h0
  rcases Nat.eq_zero_or_pos Tot with hT0 | hT0
  · rw [hT0, Nat.cast_zero, mul_zero]; exact hRHS
  -- a witness triple fixes the marginal types `A`, `D`
  obtain ⟨X₀, -, hX₀⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by omega : Tot ≠ 0)
  obtain ⟨Y₀, -, hY₀⟩ := Finset.exists_ne_zero_of_sum_ne_zero hX₀
  obtain ⟨σ₀, hσ₀⟩ := Finset.card_pos.1 (Nat.pos_of_ne_zero hY₀)
  have hσ₀' := (Finset.mem_filter.1 hσ₀).2
  set A : ι → ℕ := fun a => #{v | X₀ v = a}
  set D : ι → ℕ := fun b => #{v | Y₀ v = b}
  have hrow : ∀ a, ∑ b, N a b = (d + 1) * A a := by
    intro a
    have h1 := sum_jc_right (fun s : Fin n × Fin (d + 1) => X₀ s.1)
      ((fun s : Fin n × Fin (d + 1) => Y₀ s.1) ∘ ⇑σ₀) a
    rw [hσ₀', card_stubs] at h1
    exact h1
  have hcol : ∀ b, ∑ a, N a b = (d + 1) * D b := by
    intro b
    have h1 := sum_jc_left (fun s : Fin n × Fin (d + 1) => X₀ s.1)
      ((fun s : Fin n × Fin (d + 1) => Y₀ s.1) ∘ ⇑σ₀) b
    rw [hσ₀', card_fiber_comp_perm (fun s : Fin n × Fin (d + 1) => Y₀ s.1) σ₀ b,
      card_stubs] at h1
    exact h1
  have hA : ∑ a, A a = n := by
    simp only [A]
    rw [← Finset.card_eq_sum_card_fiberwise (f := X₀) (t := univ) (fun _ _ => mem_univ _),
      Finset.card_univ, Fintype.card_fin]
  have hD : ∑ b, D b = n := by
    simp only [D]
    rw [← Finset.card_eq_sum_card_fiberwise (f := Y₀) (t := univ) (fun _ _ => mem_univ _),
      Finset.card_univ, Fintype.card_fin]
  -- counting
  have hcount := tot_mul_le (n := n) (Nat.succ_pos d) N A D hrow hcol
  have hXc := card_type_le (S := Fin n) A
  have hYc := card_type_le (S := Fin n) D
  rw [Fintype.card_fin] at hXc hYc
  have hnat : Tot * (∏ a, ∏ b, (N a b).factorial) * (∏ a, (A a).factorial) *
      (∏ b, (D b).factorial) ≤ n.factorial * n.factorial *
        (∏ a, ((d + 1) * A a).factorial) * ∏ b, ((d + 1) * D b).factorial := by
    calc Tot * (∏ a, ∏ b, (N a b).factorial) * (∏ a, (A a).factorial) *
          (∏ b, (D b).factorial)
        ≤ (#{X : Fin n → ι | ∀ a, #{v | X v = a} = A a} *
            (#{Y : Fin n → ι | ∀ b, #{v | Y v = b} = D b} *
              ((∏ a, ((d + 1) * A a).factorial) * ∏ b, ((d + 1) * D b).factorial))) *
            (∏ a, (A a).factorial) * (∏ b, (D b).factorial) := by gcongr
      _ = (#{X : Fin n → ι | ∀ a, #{v | X v = a} = A a} * ∏ a, (A a).factorial) *
            (#{Y : Fin n → ι | ∀ b, #{v | Y v = b} = D b} * ∏ b, (D b).factorial) *
            (∏ a, ((d + 1) * A a).factorial) * ∏ b, ((d + 1) * D b).factorial := by ring
      _ ≤ n.factorial * n.factorial *
            (∏ a, ((d + 1) * A a).factorial) * ∏ b, ((d + 1) * D b).factorial := by gcongr
  have hreal : (Tot : ℝ) * (∏ a, ∏ b, ((N a b).factorial : ℝ)) * (∏ a, ((A a).factorial : ℝ)) *
      (∏ b, ((D b).factorial : ℝ)) ≤ (n.factorial : ℝ) * n.factorial *
        (∏ a, (((d + 1) * A a).factorial : ℝ)) * ∏ b, (((d + 1) * D b).factorial : ℝ) := by
    exact_mod_cast hnat
  -- Stirling
  have hup := type_upper T hT d n hn A D N hrow hcol hA hD hsupp
  have hallowed : Allowed T (Qt n d N) := by
    have hm : (0 : ℝ) < (n : ℝ) * ((d + 1 : ℕ) : ℝ) := by positivity
    refine ⟨fun a b => by unfold Qt; positivity, ?_, fun a b hab => ?_⟩
    · unfold Qt
      simp_rw [← Finset.sum_div]
      rw [div_eq_one_iff_eq hm.ne']
      have : ∑ a, ∑ b, (N a b : ℝ) = ∑ a, ((d + 1 : ℕ) : ℝ) * A a := by
        refine Finset.sum_congr rfl fun a _ => ?_
        exact_mod_cast hrow a
      rw [this, ← Finset.mul_sum]
      have hA' : ∑ a, (A a : ℝ) = n := by exact_mod_cast hA
      rw [hA', mul_comm]
    · rcases Nat.eq_zero_or_pos (N a b) with h0 | h0
      · simp [Qt, h0] at hab
      · exact hsupp a b h0
  have hPhi := hc _ hallowed hP
  have hexp : Real.exp (n * Phi T (Qt n d N) d) ≤ Real.exp (n * c) :=
    Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hPhi (Nat.cast_nonneg n))
  have hpos : (0 : ℝ) < (∏ a, ((A a).factorial : ℝ)) * (∏ b, ((D b).factorial : ℝ)) *
      (∏ a, ∏ b, ((N a b).factorial : ℝ)) := by positivity
  have hTN0 : 0 ≤ ∏ a, ∏ b, T a b ^ N a b :=
    Finset.prod_nonneg fun a _ => Finset.prod_nonneg fun b _ => pow_nonneg (hT a b) _
  have hE : 0 ≤ (Real.exp 1 * (((n * (d + 1) : ℕ) : ℝ) + 1)) ^
      (2 + Fintype.card ι + Fintype.card ι) := by positivity
  have hF : 0 ≤ (∏ a, ((A a).factorial : ℝ)) * (∏ b, ((D b).factorial : ℝ)) *
      (∏ a, ∏ b, ((N a b).factorial : ℝ)) * ((n * (d + 1)).factorial : ℝ) := by positivity
  have key : ((∏ a, ((A a).factorial : ℝ)) * (∏ b, ((D b).factorial : ℝ)) *
      (∏ a, ∏ b, ((N a b).factorial : ℝ))) * ((∏ a, ∏ b, T a b ^ N a b) * Tot) ≤
      ((∏ a, ((A a).factorial : ℝ)) * (∏ b, ((D b).factorial : ℝ)) *
        (∏ a, ∏ b, ((N a b).factorial : ℝ))) *
        ((Real.exp 1 * (((n * (d + 1) : ℕ) : ℝ) + 1)) ^ (2 + Fintype.card ι + Fintype.card ι) *
          ((n * (d + 1)).factorial : ℝ) * Real.exp (n * c)) := by
    calc ((∏ a, ((A a).factorial : ℝ)) * (∏ b, ((D b).factorial : ℝ)) *
          (∏ a, ∏ b, ((N a b).factorial : ℝ))) * ((∏ a, ∏ b, T a b ^ N a b) * Tot)
        = ((Tot : ℝ) * (∏ a, ∏ b, ((N a b).factorial : ℝ)) * (∏ a, ((A a).factorial : ℝ)) *
            (∏ b, ((D b).factorial : ℝ))) * ∏ a, ∏ b, T a b ^ N a b := by ring
      _ ≤ ((n.factorial : ℝ) * n.factorial * (∏ a, (((d + 1) * A a).factorial : ℝ)) *
            ∏ b, (((d + 1) * D b).factorial : ℝ)) * ∏ a, ∏ b, T a b ^ N a b :=
          mul_le_mul_of_nonneg_right hreal hTN0
      _ ≤ (Real.exp 1 * (((n * (d + 1) : ℕ) : ℝ) + 1)) ^ (2 + Fintype.card ι + Fintype.card ι) *
            ((∏ a, ((A a).factorial : ℝ)) * (∏ b, ((D b).factorial : ℝ)) *
              (∏ a, ∏ b, ((N a b).factorial : ℝ)) * ((n * (d + 1)).factorial : ℝ)) *
            Real.exp (n * Phi T (Qt n d N) d) := hup
      _ ≤ (Real.exp 1 * (((n * (d + 1) : ℕ) : ℝ) + 1)) ^ (2 + Fintype.card ι + Fintype.card ι) *
            ((∏ a, ((A a).factorial : ℝ)) * (∏ b, ((D b).factorial : ℝ)) *
              (∏ a, ∏ b, ((N a b).factorial : ℝ)) * ((n * (d + 1)).factorial : ℝ)) *
            Real.exp (n * c) := mul_le_mul_of_nonneg_left hexp (mul_nonneg hE hF)
      _ = _ := by ring
  exact le_of_mul_le_mul_left key hpos

/-- **Core type bound** (01 (3), upper half). Literally the statement left open as
`ConcAudit.typeSum_le`. -/
theorem typeSum_le (T : ι → ι → ℝ) (hT : ∀ i j, 0 ≤ T i j) (d : ℕ)
    (P : (ι → ι → ℝ) → Prop) (c : ℝ)
    (hc : ∀ Q, Allowed T Q → P Q → Phi T Q d ≤ c) :
    ∃ C : ℝ, ∃ k : ℕ, ∀ n : ℕ, 0 < n →
      ∑ σ : Cfg n (d + 1), ∑ X : Fin n → ι, ∑ Y : Fin n → ι,
        (if P (edgeTable σ X Y) then ∏ s, T (X s.1) (Y (σ s).1) else 0) ≤
      ((n * (d + 1)).factorial : ℝ) * (C * (n : ℝ) ^ k) * Real.exp (n * c) := by
  set m := Fintype.card ι
  set kE := 2 + m + m
  refine ⟨((d : ℝ) + 2) ^ (m * m) * (Real.exp 1 * ((d : ℝ) + 2)) ^ kE, m * m + kE,
    fun n hn => ?_⟩
  set K := n * (d + 1)
  set E := Real.exp 1 * ((K : ℝ) + 1)
  set Nset : Finset (ι → ι → ℕ) :=
    Fintype.piFinset fun _ : ι => Fintype.piFinset fun _ : ι => range (K + 1)
  set G : (ι → ι → ℕ) → ℝ := fun N => if P (Qt n d N) then ∏ a, ∏ b, T a b ^ N a b else 0
  set cnt : Cfg n (d + 1) → (Fin n → ι) → (Fin n → ι) → ι → ι → ℕ := fun σ X Y =>
    jc (fun s : Fin n × Fin (d + 1) => X s.1) ((fun s : Fin n × Fin (d + 1) => Y s.1) ∘ ⇑σ)
  have hcnt_mem : ∀ σ X Y, cnt σ X Y ∈ Nset := by
    intro σ X Y
    simp only [Nset, Fintype.mem_piFinset, Finset.mem_range]
    intro a b
    have : cnt σ X Y a b ≤ K := by
      simp only [cnt, jc]
      refine (Finset.card_le_univ _).trans ?_
      rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    omega
  have hterm : ∀ σ X Y, (if P (edgeTable σ X Y) then ∏ s, T (X s.1) (Y (σ s).1) else 0) =
      G (cnt σ X Y) := by
    intro σ X Y
    have h1 := prod_eq_prod_pow_jc T (fun s : Fin n × Fin (d + 1) => X s.1)
      ((fun s : Fin n × Fin (d + 1) => Y s.1) ∘ ⇑σ)
    simp only [Function.comp_apply] at h1
    rw [edgeTable_eq_Qt, h1]
  have hfib : ∀ X Y : Fin n → ι, ∑ σ : Cfg n (d + 1), G (cnt σ X Y) =
      ∑ N ∈ Nset, G N * (#{σ : Cfg n (d + 1) | cnt σ X Y = N} : ℕ) := by
    intro X Y
    rw [← Finset.sum_fiberwise_of_maps_to (s := univ) (t := Nset) (g := fun σ => cnt σ X Y)
      (fun σ _ => hcnt_mem σ X Y)]
    refine Finset.sum_congr rfl fun N _ => ?_
    rw [Finset.sum_congr rfl (fun σ hσ => by rw [(Finset.mem_filter.1 hσ).2]),
      Finset.sum_const, nsmul_eq_mul, mul_comm]
  calc ∑ σ : Cfg n (d + 1), ∑ X : Fin n → ι, ∑ Y : Fin n → ι,
        (if P (edgeTable σ X Y) then ∏ s, T (X s.1) (Y (σ s).1) else 0)
      = ∑ X : Fin n → ι, ∑ Y : Fin n → ι, ∑ σ : Cfg n (d + 1), G (cnt σ X Y) := by
        simp_rw [hterm]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun X _ => Finset.sum_comm
    _ = ∑ X : Fin n → ι, ∑ Y : Fin n → ι, ∑ N ∈ Nset,
          G N * (#{σ : Cfg n (d + 1) | cnt σ X Y = N} : ℕ) := by
        simp_rw [hfib]
    _ = ∑ X : Fin n → ι, ∑ N ∈ Nset, ∑ Y : Fin n → ι,
          G N * (#{σ : Cfg n (d + 1) | cnt σ X Y = N} : ℕ) :=
        Finset.sum_congr rfl fun X _ => Finset.sum_comm
    _ = ∑ N ∈ Nset, ∑ X : Fin n → ι, ∑ Y : Fin n → ι,
          G N * (#{σ : Cfg n (d + 1) | cnt σ X Y = N} : ℕ) := Finset.sum_comm
    _ = ∑ N ∈ Nset, G N * ((∑ X : Fin n → ι, ∑ Y : Fin n → ι,
          #{σ : Cfg n (d + 1) | cnt σ X Y = N} : ℕ) : ℝ) := by
        refine Finset.sum_congr rfl fun N _ => ?_
        rw [Nat.cast_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun X _ => ?_
        rw [Nat.cast_sum, Finset.mul_sum]
    _ ≤ ∑ _N ∈ Nset, E ^ kE * (K.factorial : ℝ) * Real.exp (n * c) := by
        refine Finset.sum_le_sum fun N _ => ?_
        exact typeTerm_le T hT d P c hc n hn N
    _ = (#Nset : ℝ) * (E ^ kE * (K.factorial : ℝ) * Real.exp (n * c)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (K.factorial : ℝ) *
          ((((d : ℝ) + 2) ^ (m * m) * (Real.exp 1 * ((d : ℝ) + 2)) ^ kE) * (n : ℝ) ^ (m * m + kE)) *
          Real.exp (n * c) := by
        have hNs : (#Nset : ℝ) = ((K : ℝ) + 1) ^ (m * m) := by
          simp only [Nset, Fintype.card_piFinset, Finset.card_range, Finset.prod_const,
            Finset.card_univ]
          push_cast
          rw [← pow_mul]
        rw [hNs]
        have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
        have hK1 : (K : ℝ) + 1 ≤ ((d : ℝ) + 2) * n := by
          simp only [K]; push_cast; nlinarith
        have hE1 : E ≤ Real.exp 1 * ((d : ℝ) + 2) * n := by
          simp only [E]
          have := Real.exp_pos 1
          nlinarith
        have hK0 : 0 ≤ (K : ℝ) + 1 := by positivity
        have hE0 : 0 ≤ E := by positivity
        have h1 : ((K : ℝ) + 1) ^ (m * m) ≤ (((d : ℝ) + 2) * n) ^ (m * m) :=
          pow_le_pow_left₀ hK0 hK1 _
        have h2 : E ^ kE ≤ (Real.exp 1 * ((d : ℝ) + 2) * n) ^ kE := pow_le_pow_left₀ hE0 hE1 _
        have hF : 0 ≤ (K.factorial : ℝ) * Real.exp (n * c) := by positivity
        calc ((K : ℝ) + 1) ^ (m * m) * (E ^ kE * (K.factorial : ℝ) * Real.exp (n * c))
            = (((K : ℝ) + 1) ^ (m * m) * E ^ kE) * ((K.factorial : ℝ) * Real.exp (n * c)) := by
              ring
          _ ≤ ((((d : ℝ) + 2) * n) ^ (m * m) * (Real.exp 1 * ((d : ℝ) + 2) * n) ^ kE) *
                ((K.factorial : ℝ) * Real.exp (n * c)) := by
              gcongr
          _ = _ := by simp only [mul_pow, pow_add]; ring

theorem tendsto_poly_exp (C : ℝ) (k : ℕ) {a : ℝ} (ha : 0 < a) :
    Tendsto (fun n : ℕ => C * (n : ℝ) ^ k * Real.exp (-(a * n))) atTop (𝓝 0) := by
  have h1 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k).comp
    (tendsto_natCast_atTop_atTop.const_mul_atTop ha)
  have h2 := h1.const_mul (C / a ^ k)
  rw [mul_zero] at h2
  refine h2.congr fun n => ?_
  simp only [Function.comp_apply]
  rw [mul_pow]
  field_simp

/-- `cfgZ²` is the first-moment sum for the table `K ⊗ K` (two replicas). -/
theorem cfgZ_sq_eq {n Δ q : ℕ} {B : ℝ} (σ : Cfg n Δ) :
    cfgZ q B σ ^ 2 = ∑ X : Fin n → Fin q × Fin q, ∑ Y : Fin n → Fin q × Fin q,
      ∏ s, tensor (Kt q B) (Kt q B) (X s.1) (Y (σ s).1) := by
  set e := Equiv.arrowProdEquivProdArrow (Fin n) (fun _ => Fin q) (fun _ => Fin q)
  have hX : ∀ g : (Fin n → Fin q × Fin q) → ℝ,
      ∑ X, g X = ∑ x₁ : Fin n → Fin q, ∑ x₂ : Fin n → Fin q, g (e.symm (x₁, x₂)) := by
    intro g
    rw [← Fintype.sum_prod_type', ← e.symm.sum_comp]
  rw [sq, cfgZ, Finset.sum_mul_sum]
  simp_rw [Finset.sum_mul_sum]
  rw [hX]
  refine Finset.sum_congr rfl fun x₁ _ => ?_
  refine Finset.sum_congr rfl fun x₂ _ => ?_
  rw [hX]
  refine Finset.sum_congr rfl fun y₁ _ => Finset.sum_congr rfl fun y₂ _ => ?_
  unfold cfgWeight tensor Kt
  rw [← Finset.prod_mul_distrib]
  rfl

/-- **The second moment** (01 (4), second part): `E[Z²] ≤ e^{2nM + o(n)}`. -/
theorem secondMoment_le_proof {q d : ℕ} {B : ℝ} (h : ParamRange q d B) (η : ℝ) (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop, ∑ σ : Cfg n (d + 1), cfgZ q B σ ^ 2 ≤
      ((n * (d + 1)).factorial : ℝ) * Real.exp (n * (2 * Mexp q d B + η)) := by
  have hK := Kt_nonneg (q := q) h.hB0
  have hKK : ∀ i j, 0 ≤ tensor (Kt q B) (Kt q B) i j := fun i j => mul_nonneg (hK _ _) (hK _ _)
  obtain ⟨C, k, hC⟩ := typeSum_le (tensor (Kt q B) (Kt q B)) hKK d (fun _ => True)
    (2 * Mexp q d B) (fun Q hQ _ => twoReplica_Phi_le h.hB0 h.hq2 h.hd1 hQ)
  have htend := tendsto_poly_exp C k hη
  filter_upwards [htend.eventually (gt_mem_nhds zero_lt_one), eventually_gt_atTop 0]
    with n h1 hn
  rw [Finset.sum_congr rfl fun σ _ => cfgZ_sq_eq σ]
  have hb := hC n hn
  simp only [↓reduceIte] at hb
  have hCle : C * (n : ℝ) ^ k ≤ Real.exp (η * n) := by
    have e : C * (n : ℝ) ^ k = (C * (n : ℝ) ^ k * Real.exp (-(η * n))) * Real.exp (η * n) := by
      rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
    rw [e]
    have := Real.exp_pos (η * n)
    nlinarith
  have hexp : Real.exp (n * (2 * Mexp q d B + η)) =
      Real.exp (n * (2 * Mexp q d B)) * Real.exp (η * n) := by
    rw [← Real.exp_add]; ring_nf
  calc _ ≤ ((n * (d + 1)).factorial : ℝ) * (C * (n : ℝ) ^ k) *
        Real.exp (n * (2 * Mexp q d B)) := hb
    _ ≤ ((n * (d + 1)).factorial : ℝ) * Real.exp (η * n) * Real.exp (n * (2 * Mexp q d B)) := by
        gcongr
    _ = ((n * (d + 1)).factorial : ℝ) * Real.exp (n * (2 * Mexp q d B + η)) := by
        rw [hexp]; ring

end

end Potts.Hardness.Ports.AsymMoments
