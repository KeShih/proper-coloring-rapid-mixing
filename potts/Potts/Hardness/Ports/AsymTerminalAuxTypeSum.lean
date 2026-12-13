import Potts.Hardness.Ports.AsymTerminalAuxCount
import Potts.Hardness.Ports.AsymTerminalAuxStirling
import Potts.Hardness.Ports.AsymDefs

/-!
# Layer (ii), §3 helpers: sums over spins and matchings grouped by type

For colourings `X, Y : Fin n → χ` and a configuration `σ` with `Δ = d + 1` stubs per
vertex, `typ X Y σ` is the joint edge-count matrix `N_ij = #{s | X s.1 = i ∧ Y (σ s).1 = j}`
(the empirical edge table times `nΔ`). `typeSum_eq` is the exact identity

`Σ_{X, Y, σ} g(typ X Y σ) = Σ_{N, A, D consistent} W(A, D, N) g(N)`

with `W = n!² ∏(ΔA)! ∏(ΔD)! / (∏A! ∏D! ∏N!)` (`typeWeight`), from the exact counts of
`AsymTerminalAuxCount`.
-/

open Finset

namespace Potts.Hardness.Ports.AsymTerminal

open Potts.Hardness.Ports

noncomputable section

variable {χ : Type*} [Fintype χ] [DecidableEq χ] {n d : ℕ}

/-- Colour counts of a vertex colouring. -/
def cnt (X : Fin n → χ) (i : χ) : ℕ := #{v | X v = i}

/-- The joint edge type of `(X, Y, σ)`. -/
def typ (X Y : Fin n → χ) (σ : Cfg n (d + 1)) : χ → χ → ℕ :=
  jointCount (fun s : Fin n × Fin (d + 1) => X s.1) ((fun s : Fin n × Fin (d + 1) => Y s.1) ∘ ⇑σ)

theorem typ_apply (X Y : Fin n → χ) (σ : Cfg n (d + 1)) (i j : χ) :
    typ X Y σ i j = #{s : Fin n × Fin (d + 1) | X s.1 = i ∧ Y (σ s).1 = j} := rfl

theorem edgeTable_eq_typeTable (X Y : Fin n → χ) (σ : Cfg n (d + 1)) :
    edgeTable σ X Y = typeTable n d (typ X Y σ) := by
  funext i j
  simp only [edgeTable, typeTable, typ_apply]
  congr 2
  congr 1
  ext s
  simp only [mem_filter]

/-- Consistency of a type `(A, D, N)`. -/
def TypeCons (n d : ℕ) (A D : χ → ℕ) (N : χ → χ → ℕ) : Prop :=
  ∑ i, A i = n ∧ ∑ j, D j = n ∧ (∀ i, ∑ j, N i j = (d + 1) * A i) ∧
    (∀ j, ∑ i, N i j = (d + 1) * D j)

instance (n d : ℕ) (A D : χ → ℕ) (N : χ → χ → ℕ) : Decidable (TypeCons n d A D N) := by
  unfold TypeCons; infer_instance

/-- Candidate vertex counts. -/
def AC (χ : Type*) [Fintype χ] [DecidableEq χ] (n : ℕ) : Finset (χ → ℕ) :=
  Fintype.piFinset fun _ => range (n + 1)

/-- Candidate edge counts. -/
def NC (χ : Type*) [Fintype χ] [DecidableEq χ] (K : ℕ) : Finset (χ → χ → ℕ) :=
  Fintype.piFinset fun _ => Fintype.piFinset fun _ => range (K + 1)

theorem card_AC (n : ℕ) : #(AC χ n) = (n + 1) ^ Fintype.card χ := by
  simp [AC]

theorem card_NC (K : ℕ) : #(NC χ K) = ((K + 1) ^ Fintype.card χ) ^ Fintype.card χ := by
  simp [NC]

theorem sum_cnt (X : Fin n → χ) : ∑ i, cnt X i = n := by
  have := card_eq_sum_card_fiberwise (f := X) (s := univ) (t := univ)
    (fun _ _ => mem_coe.2 (mem_univ _))
  simp only [card_univ, Fintype.card_fin] at this
  exact this.symm

theorem cnt_le (X : Fin n → χ) (i : χ) : cnt X i ≤ n :=
  calc cnt X i ≤ ∑ i', cnt X i' := single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ i)
    _ = n := sum_cnt X

theorem card_stub_fiber (X : Fin n → χ) (i : χ) :
    #{s : Fin n × Fin (d + 1) | X s.1 = i} = (d + 1) * cnt X i := by
  have : (univ.filter fun s : Fin n × Fin (d + 1) => X s.1 = i) =
      (univ.filter fun v => X v = i) ×ˢ (univ : Finset (Fin (d + 1))) := by
    ext ⟨a, b⟩; simp
  rw [this, card_product, card_univ, Fintype.card_fin, mul_comm]; rfl

theorem sum_comp_eq_sum_card {ι κ : Type*} [DecidableEq κ] (s : Finset ι) (t : Finset κ)
    (g : ι → κ) (h : ∀ i ∈ s, g i ∈ t) (f : κ → ℝ) :
    ∑ i ∈ s, f (g i) = ∑ j ∈ t, (#{i ∈ s | g i = j} : ℝ) * f j := by
  rw [← sum_fiberwise_of_maps_to' h]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_const, nsmul_eq_mul]

/-- Number of colourings with prescribed counts. -/
theorem card_cnt_eq (A : χ → ℕ) :
    (#{X : Fin n → χ | cnt X = A} : ℝ) =
      if ∑ i, A i = n then (n.factorial : ℝ) / ∏ i, ((A i).factorial : ℝ) else 0 := by
  split_ifs with hA
  · obtain ⟨f₀, hf₀⟩ := exists_fun_card_fiber (S := Fin n) A (by rw [hA, Fintype.card_fin])
    have hcnt : ∀ b, #{a | f₀ a = b} = A b := fun b => by rw [← Fintype.card_subtype, hf₀]
    have h := card_fun_fiber_mul f₀
    simp_rw [hcnt, Fintype.card_fin] at h
    have hset : (univ.filter fun X : Fin n → χ => cnt X = A) =
        univ.filter fun f : Fin n → χ => ∀ b, #{a | f a = b} = A b := by
      ext X; simp only [mem_filter, mem_univ, true_and, cnt, funext_iff]
    rw [hset]
    have hpos : (0 : ℝ) < ∏ i, ((A i).factorial : ℝ) :=
      prod_pos fun i _ => by exact_mod_cast Nat.factorial_pos _
    rw [eq_div_iff hpos.ne']
    exact_mod_cast h
  · norm_cast
    rw [card_eq_zero, filter_eq_empty_iff]
    intro X _ hX
    exact hA (by rw [← hX, sum_cnt])

/-- The count of matchings of joint type `N` for colour counts `A, D` (zero if the margins
do not match). -/
def consW (n d : ℕ) (N : χ → χ → ℕ) (A D : χ → ℕ) : ℝ :=
  if (∀ i, ∑ j, N i j = (d + 1) * A i) ∧ (∀ j, ∑ i, N i j = (d + 1) * D j) then
    (∏ i, (((d + 1) * A i).factorial : ℝ)) * (∏ j, (((d + 1) * D j).factorial : ℝ)) /
      ∏ i, ∏ j, ((N i j).factorial : ℝ)
  else 0

/-- Number of configurations with prescribed joint type. -/
theorem card_typ_eq (X Y : Fin n → χ) (N : χ → χ → ℕ) :
    (#{σ : Cfg n (d + 1) | typ X Y σ = N} : ℝ) = consW n d N (cnt X) (cnt Y) := by
  unfold consW
  split_ifs with hc
  · have h := card_perm_type_mul (fun s : Fin n × Fin (d + 1) => X s.1)
      (fun s : Fin n × Fin (d + 1) => Y s.1) N
      (fun i => by rw [hc.1 i, card_stub_fiber]) (fun j => by rw [hc.2 j, card_stub_fiber])
    simp_rw [card_stub_fiber] at h
    have hpos : (0 : ℝ) < ∏ i, ∏ j, ((N i j).factorial : ℝ) :=
      prod_pos fun i _ => prod_pos fun j _ => by exact_mod_cast Nat.factorial_pos _
    rw [eq_div_iff hpos.ne']
    exact_mod_cast h
  · norm_cast
    rw [card_eq_zero, filter_eq_empty_iff]
    intro σ _ hσ
    apply hc
    constructor
    · intro i
      rw [← hσ, typ, sum_jointCount_left, card_stub_fiber]
    · intro j
      rw [← hσ, typ, sum_jointCount_right, ← card_stub_fiber (d := d) Y j]
      exact card_filter_perm σ (fun s => Y s.1 = j)

theorem typ_mem_NC (X Y : Fin n → χ) (σ : Cfg n (d + 1)) : typ X Y σ ∈ NC χ (n * (d + 1)) := by
  simp only [NC, Fintype.mem_piFinset, mem_range]
  intro i j
  have : typ X Y σ i j ≤ n * (d + 1) := by
    rw [typ_apply]
    exact (card_filter_le _ _).trans (by simp)
  omega

theorem cnt_mem_AC (X : Fin n → χ) : cnt X ∈ AC χ n := by
  simp only [AC, Fintype.mem_piFinset, mem_range]
  intro i; have := cnt_le X i; omega

theorem sum_cnt_eq_sum_card (φ : (χ → ℕ) → ℝ) :
    ∑ X : Fin n → χ, φ (cnt X) = ∑ A ∈ AC χ n, (#{X : Fin n → χ | cnt X = A} : ℝ) * φ A :=
  sum_comp_eq_sum_card univ (AC χ n) cnt (fun X _ => cnt_mem_AC X) φ

/-- **Grouping by type.** -/
theorem typeSum_eq (g : (χ → χ → ℕ) → ℝ) :
    ∑ X : Fin n → χ, ∑ Y : Fin n → χ, ∑ σ : Cfg n (d + 1), g (typ X Y σ) =
      ∑ N ∈ NC χ (n * (d + 1)), ∑ A ∈ AC χ n, ∑ D ∈ AC χ n,
        if TypeCons n d A D N then typeWeight n d A D N * g N else 0 := by
  have h1 : ∀ X Y : Fin n → χ, ∑ σ : Cfg n (d + 1), g (typ X Y σ) =
      ∑ N ∈ NC χ (n * (d + 1)), consW n d N (cnt X) (cnt Y) * g N := by
    intro X Y
    rw [sum_comp_eq_sum_card univ _ (typ X Y) (fun σ _ => typ_mem_NC X Y σ) g]
    refine sum_congr rfl fun N _ => ?_
    rw [card_typ_eq]
  calc ∑ X : Fin n → χ, ∑ Y : Fin n → χ, ∑ σ : Cfg n (d + 1), g (typ X Y σ)
      = ∑ X : Fin n → χ, ∑ Y : Fin n → χ, ∑ N ∈ NC χ (n * (d + 1)),
          consW n d N (cnt X) (cnt Y) * g N :=
        sum_congr rfl fun X _ => sum_congr rfl fun Y _ => h1 X Y
    _ = ∑ X : Fin n → χ, ∑ N ∈ NC χ (n * (d + 1)), ∑ Y : Fin n → χ,
          consW n d N (cnt X) (cnt Y) * g N := sum_congr rfl fun X _ => sum_comm
    _ = ∑ N ∈ NC χ (n * (d + 1)), ∑ X : Fin n → χ, ∑ Y : Fin n → χ,
          consW n d N (cnt X) (cnt Y) * g N := sum_comm
    _ = ∑ N ∈ NC χ (n * (d + 1)), ∑ A ∈ AC χ n, ∑ D ∈ AC χ n,
          if TypeCons n d A D N then typeWeight n d A D N * g N else 0 := by
        refine sum_congr rfl fun N _ => ?_
        calc ∑ X : Fin n → χ, ∑ Y : Fin n → χ, consW n d N (cnt X) (cnt Y) * g N
            = ∑ X : Fin n → χ, ∑ D ∈ AC χ n, (#{Y : Fin n → χ | cnt Y = D} : ℝ) *
                (consW n d N (cnt X) D * g N) :=
              sum_congr rfl fun X _ => sum_cnt_eq_sum_card (fun D => consW n d N (cnt X) D * g N)
          _ = ∑ D ∈ AC χ n, ∑ X : Fin n → χ, (#{Y : Fin n → χ | cnt Y = D} : ℝ) *
                (consW n d N (cnt X) D * g N) := sum_comm
          _ = ∑ D ∈ AC χ n, ∑ A ∈ AC χ n, (#{X : Fin n → χ | cnt X = A} : ℝ) *
                ((#{Y : Fin n → χ | cnt Y = D} : ℝ) * (consW n d N A D * g N)) :=
              sum_congr rfl fun D _ => sum_cnt_eq_sum_card
                (fun A => (#{Y : Fin n → χ | cnt Y = D} : ℝ) * (consW n d N A D * g N))
          _ = ∑ A ∈ AC χ n, ∑ D ∈ AC χ n, (#{X : Fin n → χ | cnt X = A} : ℝ) *
                ((#{Y : Fin n → χ | cnt Y = D} : ℝ) * (consW n d N A D * g N)) := sum_comm
          _ = _ := by
            refine sum_congr rfl fun A _ => sum_congr rfl fun D _ => ?_
            rw [card_cnt_eq, card_cnt_eq]
            unfold consW
            by_cases hA : ∑ i, A i = n
            · by_cases hD : ∑ j, D j = n
              · by_cases hc : (∀ i, ∑ j, N i j = (d + 1) * A i) ∧
                    (∀ j, ∑ i, N i j = (d + 1) * D j)
                · rw [if_pos hA, if_pos hD, if_pos hc,
                    if_pos (show TypeCons n d A D N from ⟨hA, hD, hc.1, hc.2⟩)]
                  unfold typeWeight
                  have hfA : (0 : ℝ) < ∏ i, ((A i).factorial : ℝ) :=
                    prod_pos fun i _ => by exact_mod_cast Nat.factorial_pos _
                  have hfD : (0 : ℝ) < ∏ j, ((D j).factorial : ℝ) :=
                    prod_pos fun i _ => by exact_mod_cast Nat.factorial_pos _
                  have hfN : (0 : ℝ) < ∏ i, ∏ j, ((N i j).factorial : ℝ) :=
                    prod_pos fun i _ => prod_pos fun j _ => by exact_mod_cast Nat.factorial_pos _
                  field_simp
                · rw [if_neg hc, if_neg (show ¬ TypeCons n d A D N from
                    fun h => hc ⟨h.2.2.1, h.2.2.2⟩)]; ring
              · rw [if_neg hD, if_neg (show ¬ TypeCons n d A D N from fun h => hD h.2.1)]; ring
            · rw [if_neg hA, if_neg (show ¬ TypeCons n d A D N from fun h => hA h.1)]; ring

end

end Potts.Hardness.Ports.AsymTerminal
