import Endpoint.Sector
import Endpoint.PaletteSum

/-! # Charging the pair operators at an arbitrary positive mass -/

open Finset ColoringFiveQuarters Endpoint.Pinning Endpoint.Forest
open scoped Classical

namespace Endpoint.Palette

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj] {L : V → Finset ℕ} {s : Finset V}
  {σ : V → ℕ} {Q : Finset ℕ}

lemma active_mark {k : Walsh.Mode (B G L s σ)} {D : Finset V}
    (h : D ∈ Walsh.trees (B G L s σ) k) :
    Cube.Active G L s k.1.val.1 k.1.val.2.1 k.1.val.2.2 D := by
  obtain ⟨i, _, rfl⟩ := mem_map.mp h
  exact Cube.act i

lemma pair_card (k : Walsh.Mode (B G L s σ)) : (pair k).card = 2 := by
  simp [pair, (Cube.spec k.1).2.1]

lemma pair_sub (hL : ∀ i, L i ⊆ Q) (k : Walsh.Mode (B G L s σ)) :
    pair k ⊆ Q := by
  obtain ⟨d, hd⟩ := Walsh.trees_nonempty _ k
  obtain ⟨i, hi⟩ := (active_mark hd).ne
  obtain ⟨_, ha, hb⟩ := (active_mark hd).2.2.1 i hi
  exact insert_subset (hL i ha) (singleton_subset_iff.mpr (hL i hb))

lemma mass_pos {w : V → ℝ} (hw : ∀ i, 0 < w i) (k : Walsh.Mode (B G L s σ)) :
    0 < mass G L s σ w k := by
  obtain ⟨D, hD, he⟩ := exists_mem_eq_inf' (Walsh.trees_nonempty _ k)
    (fun d => ∑ i ∈ d, w i)
  unfold mass
  rw [he]
  exact sum_pos (fun i _ => hw i) (active_mark hD).ne

lemma mass_eq {w : V → ℝ} {k l : Walsh.Mode (B G L s σ)}
    (h : Walsh.trees (B G L s σ) k = Walsh.trees (B G L s σ) l) :
    mass G L s σ w k = mass G L s σ w l := by
  unfold mass
  congr 1

lemma sum_pairs (T : Finset ℕ) (g : Walsh.Mode (B G L s σ) → ℝ) :
    (∑ p ∈ T.powersetCard 2, ∑ k with pair k = p, g k) =
    ∑ k with pair k ⊆ T, g k := by
  simp_rw [sum_filter]
  rw [sum_comm]
  simp [mem_powersetCard, pair_card]

lemma all_pairs (hL : ∀ i, L i ⊆ Q) (g : Walsh.Mode (B G L s σ) → ℝ) :
    (∑ p ∈ Q.powersetCard 2, ∑ k with pair k = p, g k) = ∑ k, g k := by
  rw [sum_pairs]
  simp [pair_sub hL]

variable (G L s σ) (a : Walsh.Mode (B G L s σ) → ℝ) (f : ↥(pinned G L s σ) → ℝ)
  (c : Walsh.Mode (B G L s σ) → Finset V)

theorem pair_norm (p : Finset ℕ) :
    (∑ x, (action G L s σ a f p x)^2) =
      ∑ k with pair k = p, (slow (Walsh.rows (B G L s σ)) a f k)^2 := by
  let r := Walsh.rows (B G L s σ)
  let u := slow r a f
  let A := univ.filter fun k : Walsh.Mode (B G L s σ) => pair k = p
  have hh (k : Walsh.Mode (B G L s σ)) (hk : k ∈ A) :
      ∑ x, r k x * action G L s σ a f p x = u k := by
    unfold action
    simp_rw [mul_sum, ← mul_assoc]
    rw [sum_comm]
    change (∑ l ∈ A, ∑ x, r k x * r l x * u l) = _
    have h (l : Walsh.Mode (B G L s σ)) (hl : l ∈ A) :
        ∑ x, r k x * r l x * u l = if l = k then u k else 0 := by
      rw [← sum_mul, show (∑ x, r k x * r l x) = if k = l then 1 else 0 from
        orthogonal ((mem_filter.mp hk).2.trans (mem_filter.mp hl).2.symm)]
      by_cases h : k = l
      · subst l; simp
      simp [h, Ne.symm h]
    rw [sum_congr rfl h]
    simp [hk]
  change (∑ x, action G L s σ a f p x ^ 2) = ∑ k ∈ A, u k ^ 2
  simp_rw [sq]
  conv_lhs => arg 2; ext x; lhs; unfold action
  simp_rw [sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro k hk
  change (∑ x, r k x * u k * action G L s σ a f p x) = _
  simp_rw [mul_right_comm (r k _) (u k)]
  rw [← sum_mul, hh k hk]

def charge (p : Finset ℕ) :=
  ∑ k with pair k = p, (∑ i ∈ c k, spare G L s σ i) *
    slow (Walsh.rows (B G L s σ)) a f k ^ 2

def portion (T p : Finset ℕ) :=
  ∑ k with pair k = p, tripleSpare G L s σ k.1.val.1 (c k) T *
    slow (Walsh.rows (B G L s σ)) a f k ^ 2

theorem sum_portion (hL : ∀ i, L i ⊆ Q) (hc : ∀ k, c k ∈ Walsh.trees (B G L s σ) k)
    (p : Finset ℕ) :
    (∑ T ∈ Q.powersetCard 3 with p ⊆ T, portion G L s σ a f c T p) =
      charge G L s σ a f c p + 2 * ((Q.card : ℝ) - 3) * ∑ x, (action G L s σ a f p x)^2 := by
  rw [pair_norm]
  unfold portion charge
  rw [sum_comm, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun k hk => ?_
  rw [← sum_mul, ← (mem_filter.mp hk).2]
  rw [show (∑ T ∈ Q.powersetCard 3 with pair k ⊆ T,
      tripleSpare G L s σ k.1.val.1 (c k) T) = _ from
      sum_tripleSpare hL (Cube.spec k.1).1 (Cube.spec k.1).2.1 (active_mark (hc k))]
  ring

end

end Endpoint.Palette
