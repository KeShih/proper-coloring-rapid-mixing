import Potts.Rotor.Walk
import Mathlib.Algebra.Ring.Parity

/-! # Induced cycles and the lap test (note 03, §2.1)

An induced cycle is a list `c = [c₀, …, c_{b-1}]` of distinct vertices,
`b ≥ 3`, whose adjacencies are exactly the cyclically consecutive pairs.
The *lap test* walks the hole from `c₀` twice around the cycle
(`lapW c = c ++ c.take (b-1)`, `2b-1` vertices). If it never finds a legal
fill, then at every vertex the two cycle neighbours carry the same
unordered pair of colors at both visits (the exterior colors are
unchanged). Comparing the two laps gives `x c_{i+2} = x c_i`,
`x c₁ ≠ x c₂` and `x c₁ = x c_{b-2}`: the tokens on `c - c₀` alternate,
so `b` is odd and one lap swaps the two colors on `c - c₀`.
-/

open Finset

set_option linter.unusedSectionVars false

namespace Potts.Rotor

variable {V : Type*} [Fintype V] [DecidableEq V] {C : Type*} [DecidableEq C]

/-- Positions `i, j` are cyclically consecutive on a cycle of length `b`. -/
def CycAdj (b i j : ℕ) : Prop :=
  j = i + 1 ∨ i = j + 1 ∨ (i = 0 ∧ j + 1 = b) ∨ (j = 0 ∧ i + 1 = b)

/-- `c` lists the vertices of an induced cycle of `G` in cyclic order. -/
structure IndCyc (G : SimpleGraph V) (c : List V) : Prop where
  nodup : c.Nodup
  three : 3 ≤ c.length
  adj : ∀ i j (hi : i < c.length) (hj : j < c.length), G.Adj c[i] c[j] ↔ CycAdj c.length i j

/-- The lap-test walk: twice around the cycle from `c₀`, stopping at `c_{b-2}`. -/
def lapW (c : List V) : List V := c ++ c.take (c.length - 1)

/-- One full lap, returning to `c₀`. -/
def lap1 (c : List V) : List V := c ++ c.take 1

variable {G : SimpleGraph V} [DecidableRel G.Adj] {U : Finset V} {L : V → Finset C}
  {c : List V}

theorem IndCyc.rotate_one (h : IndCyc G c) : IndCyc G (c.rotate 1) := by
  have hb := h.three
  refine ⟨List.nodup_rotate.mpr h.nodup, by simpa using hb, ?_⟩
  intro i j hi hj
  have hi' : i < c.length := by simpa using hi
  have hj' : j < c.length := by simpa using hj
  rw [show CycAdj (c.rotate 1).length i j ↔ CycAdj c.length i j by rw [List.length_rotate]]
  rw [List.getElem_rotate, List.getElem_rotate]
  rw [h.adj _ _ (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega))]
  have key : ∀ m, m < c.length → (m + 1) % c.length = if m + 1 < c.length then m + 1 else 0 := by
    intro m hm
    split_ifs with h1
    · exact Nat.mod_eq_of_lt h1
    · have : m + 1 = c.length := by omega
      rw [this, Nat.mod_self]
  rw [key i hi', key j hj']
  have hlen : (c.rotate 1).length = c.length := List.length_rotate _ _
  unfold CycAdj
  split_ifs <;> (try simp only [false_and, true_and, or_false, false_or]) <;> omega

theorem IndCyc.rotate (h : IndCyc G c) (k : ℕ) : IndCyc G (c.rotate k) := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    rw [← List.rotate_rotate]
    exact ih.rotate_one

/-- An induced cycle can be listed from any of its vertices. -/
theorem IndCyc.exists_rotate (h : IndCyc G c) {v : V} (hv : v ∈ c) :
    ∃ c', IndCyc G c' ∧ c'.head? = some v ∧ (∀ u, u ∈ c' ↔ u ∈ c) ∧ c'.length = c.length ∧
      c'.tail.toFinset = c.toFinset.erase v := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hv
  have hhead : (c.rotate i).head? = some c[i] := by
    rw [List.head?_rotate hi, List.getElem?_eq_getElem hi]
  refine ⟨c.rotate i, h.rotate i, hhead, fun u => List.mem_rotate, List.length_rotate _ _, ?_⟩
  have hnd : (c.rotate i).Nodup := List.nodup_rotate.mpr h.nodup
  obtain ⟨a, t, ht⟩ := List.exists_cons_of_ne_nil
    (List.ne_nil_of_length_pos (by rw [List.length_rotate]; omega) : c.rotate i ≠ [])
  rw [ht] at hhead hnd
  simp only [List.head?_cons, Option.some.injEq] at hhead
  subst hhead
  rw [ht, List.tail_cons]
  ext u
  simp only [List.mem_toFinset, Finset.mem_erase]
  constructor
  · intro hu
    refine ⟨fun e => (List.nodup_cons.mp hnd).1 (e ▸ hu), ?_⟩
    rw [← List.mem_rotate (n := i), ht]
    exact List.mem_cons_of_mem _ hu
  · rintro ⟨hne, hu⟩
    rw [← List.mem_rotate (n := i), ht] at hu
    rcases List.mem_cons.mp hu with rfl | hu
    · exact (hne rfl).elim
    · exact hu

theorem IndCyc.adj_succ (h : IndCyc G c) (i : ℕ) (hi : i + 1 < c.length) :
    G.Adj c[i] c[i + 1] :=
  (h.adj i (i + 1) (by omega) hi).mpr (Or.inl rfl)

theorem IndCyc.adj_last (h : IndCyc G c) :
    G.Adj (c[c.length - 1]'(by have := h.three; omega)) (c[0]'(by have := h.three; omega)) := by
  have := h.three
  exact (h.adj _ _ _ _).mpr (Or.inr (Or.inr (Or.inr ⟨rfl, by omega⟩)))

theorem IndCyc.chain_adj (h : IndCyc G c) : c.IsChain G.Adj :=
  List.isChain_iff_getElem.mpr (fun i hi => h.adj_succ i hi)

theorem IndCyc.isWalk (h : IndCyc G c) (hcU : ∀ u ∈ c, u ∈ U) :
    IsWalk G U (lapW c) (c[0]'(by have := h.three; omega))
      (c[c.length - 2]'(by have := h.three; omega)) := by
  have hb := h.three
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [lapW, List.head?_append, List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega)]
    rfl
  · rw [lapW, List.getLast?_append, List.getLast?_eq_getElem?, List.getElem?_eq_getElem]
    · simp only [List.getElem_take, List.length_take, Option.some_or]
      congr 1
      have : min (c.length - 1) c.length - 1 = c.length - 2 := by omega
      simp only [this]
    · simp; omega
  · rw [lapW, List.isChain_append]
    refine ⟨h.chain_adj, h.chain_adj.take _, ?_⟩
    intro a ha b' hb'
    rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at ha
    rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by simp; omega)] at hb'
    simp only [Option.mem_def, Option.some.injEq] at ha hb'
    subst ha hb'
    simpa using h.adj_last
  · intro u hu
    rcases List.mem_append.mp hu with hu | hu
    · exact hcU u hu
    · exact hcU u (List.mem_of_mem_take hu)

theorem IndCyc.isWalk_lap1 (h : IndCyc G c) (hcU : ∀ u ∈ c, u ∈ U) :
    IsWalk G U (lap1 c) (c[0]'(by have := h.three; omega)) (c[0]'(by have := h.three; omega)) := by
  have hb := h.three
  have e : c.take 1 = [c[0]'(by omega)] := by
    rw [List.take_one, List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega)]
    rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [lap1, List.head?_append, List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega)]
    rfl
  · rw [lap1, e, List.getLast?_append]
    simp
  · rw [lap1, e, List.isChain_append]
    refine ⟨h.chain_adj, List.IsChain.singleton _, ?_⟩
    intro a ha b' hb'
    rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at ha
    simp only [Option.mem_def, Option.some.injEq, List.head?_cons] at ha hb'
    subst ha hb'
    exact h.adj_last
  · intro u hu
    rcases List.mem_append.mp hu with hu | hu
    · exact hcU u hu
    · exact hcU u (List.mem_of_mem_take hu)

theorem length_lapW (c : List V) : (lapW c).length = 2 * c.length - 1 := by
  simp [lapW]; omega

theorem length_lap1 (h : IndCyc G c) : (lap1 c).length = c.length + 1 := by
  have := h.three
  simp [lap1]; omega

/-! ### States along the lap test -/

section LapStates

variable (x : V → Option C)

theorem cyc_take_nodup (hnd : c.Nodup) (n : ℕ) : (c.take n).Nodup :=
  hnd.sublist (List.take_sublist _ _)

/-- First lap, at the visit of `c[j]`: earlier vertices carry the next token. -/
theorem lapA_lt (hnd : c.Nodup) {j m : ℕ} (hj : j < c.length) (hm : m < j) :
    shift x (c.take (j + 1)) (c[m]'(by omega)) = x (c[m + 1]'(by omega)) := by
  have h1 := shift_getElem x (cyc_take_nodup hnd (j + 1)) m (by simp; omega)
  simpa only [List.getElem_take] using h1

theorem lapA_self {j : ℕ} (hj : j < c.length) :
    shift x (c.take (j + 1)) c[j] = x (c[0]'(by omega)) := by
  have h1 := shift_getElem_last x (p := c.take (j + 1)) j (by simp; omega)
  simpa only [List.getElem_take] using h1

theorem lapA_gt (hnd : c.Nodup) {j m : ℕ} (hm : j < m) (hmb : m < c.length) :
    shift x (c.take (j + 1)) c[m] = x c[m] := by
  apply shift_apply_of_notMem
  intro hmem
  obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.mp hmem
  rw [List.getElem_take] at he
  have := (hnd.getElem_inj_iff).mp he
  simp at hi
  omega

theorem lap_out {p : List V} (hp : ∀ u ∈ p, u ∈ c) {u : V} (hu : u ∉ c) :
    shift x p u = x u :=
  shift_apply_of_notMem x (fun h => hu (hp u h))

theorem lapB_eq (hb : 3 ≤ c.length) (i : ℕ) :
    shift x (c ++ c.take (i + 1)) =
      shift (shift x c) (c[c.length - 1]'(by omega) :: c.take (i + 1)) := by
  have hp : c.getLast? = some (c[c.length - 1]'(by omega)) := by
    rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem]
  exact shift_append' x (q := c[c.length - 1]'(by omega) :: c.take (i + 1)) hp rfl

theorem lapB_nodup (hnd : c.Nodup) (hb : 3 ≤ c.length) {i : ℕ} (hi : i + 2 ≤ c.length) :
    (c[c.length - 1]'(by omega) :: c.take (i + 1)).Nodup := by
  refine List.nodup_cons.mpr ⟨?_, cyc_take_nodup hnd _⟩
  intro hmem
  obtain ⟨k, hk, he⟩ := List.mem_iff_getElem.mp hmem
  rw [List.getElem_take] at he
  have := (hnd.getElem_inj_iff).mp he
  simp at hk
  omega

theorem lapX_lt (hnd : c.Nodup) {m : ℕ} (hm : m + 1 < c.length) :
    shift x c (c[m]'(by omega)) = x c[m + 1] :=
  shift_getElem x hnd m hm

theorem lapX_last {m : ℕ} (hm : m + 1 = c.length) :
    shift x c (c[m]'(by omega)) = x (c[0]'(by omega)) :=
  shift_getElem_last x m hm

/-- Second lap, at the visit of `c[i]`: the vertex `c_{b-1}` carries `x c₁`. -/
theorem lapB_last (hnd : c.Nodup) (hb : 3 ≤ c.length) {i m : ℕ} (hi : i + 2 ≤ c.length)
    (hm : m + 1 = c.length) :
    shift x (c ++ c.take (i + 1)) (c[m]'(by omega)) = x (c[1]'(by omega)) := by
  rw [lapB_eq x hb]
  have h1 := shift_getElem (shift x c) (lapB_nodup hnd hb hi) 0 (by simp; omega)
  have e0 : (c[c.length - 1]'(by omega) :: c.take (i + 1))[0] = c[m]'(by omega) := by
    simp only [List.getElem_cons_zero]; congr 1; omega
  have e1 : (c[c.length - 1]'(by omega) :: c.take (i + 1))[0 + 1]'(by simp; omega) =
      c[0]'(by omega) := by
    simp
  rw [e0, e1] at h1
  rw [h1]
  exact lapX_lt x hnd (by omega)

theorem lapB_lt (hnd : c.Nodup) (hb : 3 ≤ c.length) {i m : ℕ} (hi : i + 2 ≤ c.length)
    (hm : m < i) : shift x (c ++ c.take (i + 1)) (c[m]'(by omega)) = x (c[m + 2]'(by omega)) := by
  rw [lapB_eq x hb]
  have h1 := shift_getElem (shift x c) (lapB_nodup hnd hb hi) (m + 1) (by simp; omega)
  have e0 : (c[c.length - 1]'(by omega) :: c.take (i + 1))[m + 1]'(by simp; omega) =
      c[m]'(by omega) := by simp
  have e1 : (c[c.length - 1]'(by omega) :: c.take (i + 1))[m + 1 + 1]'(by simp; omega) =
      c[m + 1]'(by omega) := by simp
  rw [e0, e1] at h1
  rw [h1]
  exact lapX_lt x hnd (by omega)

theorem lapB_self (_hnd : c.Nodup) (hb : 3 ≤ c.length) {i : ℕ} (hi : i + 2 ≤ c.length) :
    shift x (c ++ c.take (i + 1)) (c[i]'(by omega)) = x (c[0]'(by omega)) := by
  rw [lapB_eq x hb]
  have h1 := shift_getElem_last (shift x c) (p := c[c.length - 1]'(by omega) :: c.take (i + 1))
    (i + 1) (by simp; omega)
  have e0 : (c[c.length - 1]'(by omega) :: c.take (i + 1))[i + 1]'(by simp; omega) =
      c[i]'(by omega) := by simp
  have e1 : (c[c.length - 1]'(by omega) :: c.take (i + 1))[0] = c[c.length - 1]'(by omega) := rfl
  rw [e0, e1] at h1
  rw [h1]
  exact lapX_last x (by omega)

theorem lapB_gt (hnd : c.Nodup) (hb : 3 ≤ c.length) {i m : ℕ} (_hi : i + 2 ≤ c.length)
    (hm : i < m) (hmb : m + 1 < c.length) :
    shift x (c ++ c.take (i + 1)) c[m] = x (c[m + 1]'(by omega)) := by
  rw [lapB_eq x hb]
  rw [shift_apply_of_notMem]
  · exact lapX_lt x hnd hmb
  · intro hmem
    rcases List.mem_cons.mp hmem with he | hmem
    · have := (hnd.getElem_inj_iff).mp he
      omega
    · obtain ⟨k, hk, he⟩ := List.mem_iff_getElem.mp hmem
      rw [List.getElem_take] at he
      have := (hnd.getElem_inj_iff).mp he
      simp at hk
      omega

end LapStates

/-! ### Saturation at a cycle vertex -/

/-- At a saturated cycle vertex, the colors of its two cycle neighbours are
the list colors not shown outside the cycle. -/
theorem pair_formula (_hc : IndCyc G c) (hcU : ∀ u ∈ c, u ∈ U) {k i₁ i₂ : ℕ}
    (hk : k < c.length) (h1 : i₁ < c.length) (h2 : i₂ < c.length)
    (hnb : ∀ j (hj : j < c.length), G.Adj c[k] c[j] ↔ (j = i₁ ∨ j = i₂))
    (hdk : (nbr G U c[k]).card ≤ (L c[k]).card) {z : V → Option C}
    (hz : ¬ Fill G U L z c[k]) :
    ({z c[i₁], z c[i₂]} : Finset (Option C)) =
      (L c[k]).image some \ ((nbr G U c[k]).filter (fun u => u ∉ c)).image z := by
  obtain ⟨himg, hinj⟩ := sat hdk hz
  have hm1 : c[i₁] ∈ nbr G U c[k] :=
    mem_nbr.mpr ⟨hcU _ (List.getElem_mem _), (hnb i₁ h1).mpr (Or.inl rfl)⟩
  have hm2 : c[i₂] ∈ nbr G U c[k] :=
    mem_nbr.mpr ⟨hcU _ (List.getElem_mem _), (hnb i₂ h2).mpr (Or.inr rfl)⟩
  rw [← himg]
  ext o
  simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_sdiff, Finset.mem_image,
    Finset.mem_filter]
  constructor
  · have key : ∀ i (hi : i < c.length), c[i] ∈ nbr G U c[k] → o = z c[i] →
        (∃ a ∈ nbr G U c[k], z a = o) ∧ ¬ ∃ a, (a ∈ nbr G U c[k] ∧ a ∉ c) ∧ z a = o := by
      intro i hi hm ho
      refine ⟨⟨c[i], hm, ho.symm⟩, ?_⟩
      rintro ⟨a, ⟨ha, hac⟩, hza⟩
      have := hinj ha hm (hza.trans ho)
      exact hac (this ▸ List.getElem_mem _)
    rintro (ho | ho)
    · exact key i₁ h1 hm1 ho
    · exact key i₂ h2 hm2 ho
  · rintro ⟨⟨a, ha, hza⟩, hn⟩
    by_cases hac : a ∈ c
    · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hac
      rcases (hnb j hj).mp (mem_nbr.mp ha).2 with rfl | rfl
      · exact Or.inl hza.symm
      · exact Or.inr hza.symm
    · exact (hn ⟨a, ⟨ha, hac⟩, hza⟩).elim

/-- Two states agreeing off the cycle, both saturated at `c[k]`, show the
same pair of colors on the cycle neighbours of `c[k]`. -/
theorem pair_eq (hc : IndCyc G c) (hcU : ∀ u ∈ c, u ∈ U) {k i₁ i₂ : ℕ}
    (hk : k < c.length) (h1 : i₁ < c.length) (h2 : i₂ < c.length)
    (hnb : ∀ j (hj : j < c.length), G.Adj c[k] c[j] ↔ (j = i₁ ∨ j = i₂))
    (hdk : (nbr G U c[k]).card ≤ (L c[k]).card) {z z' : V → Option C}
    (hzz : ∀ u, u ∉ c → z u = z' u) (hz : ¬ Fill G U L z c[k]) (hz' : ¬ Fill G U L z' c[k]) :
    ({z c[i₁], z c[i₂]} : Finset (Option C)) = {z' c[i₁], z' c[i₂]} := by
  rw [pair_formula hc hcU hk h1 h2 hnb hdk hz, pair_formula hc hcU hk h1 h2 hnb hdk hz']
  congr 1
  apply Finset.image_congr
  intro u hu
  exact hzz u (Finset.mem_filter.mp hu).2

theorem pair_ne (hc : IndCyc G c) (hcU : ∀ u ∈ c, u ∈ U) {k i₁ i₂ : ℕ}
    (hk : k < c.length) (h1 : i₁ < c.length) (h2 : i₂ < c.length)
    (hnb : ∀ j (hj : j < c.length), G.Adj c[k] c[j] ↔ (j = i₁ ∨ j = i₂)) (h12 : i₁ ≠ i₂)
    (hdk : (nbr G U c[k]).card ≤ (L c[k]).card) {z : V → Option C}
    (hz : ¬ Fill G U L z c[k]) : z c[i₁] ≠ z c[i₂] := by
  obtain ⟨-, hinj⟩ := sat hdk hz
  have hm1 : c[i₁] ∈ nbr G U c[k] :=
    mem_nbr.mpr ⟨hcU _ (List.getElem_mem _), (hnb i₁ h1).mpr (Or.inl rfl)⟩
  have hm2 : c[i₂] ∈ nbr G U c[k] :=
    mem_nbr.mpr ⟨hcU _ (List.getElem_mem _), (hnb i₂ h2).mpr (Or.inr rfl)⟩
  intro he
  exact h12 ((hc.nodup.getElem_inj_iff).mp (hinj hm1 hm2 he))

theorem pair_some (_hc : IndCyc G c) (hcU : ∀ u ∈ c, u ∈ U) {k i : ℕ}
    (hk : k < c.length) (hi : i < c.length) (hadj : G.Adj c[k] c[i])
    (hdk : (nbr G U c[k]).card ≤ (L c[k]).card) {z : V → Option C}
    (hz : ¬ Fill G U L z c[k]) : ∃ a ∈ L c[k], z c[i] = some a :=
  sat_mem hdk hz (mem_nbr.mpr ⟨hcU _ (List.getElem_mem _), hadj⟩)

theorem cyc_pair_cancel {α : Type*} [DecidableEq α] {p q r : α}
    (h : ({p, q} : Finset α) = {q, r}) (hqr : q ≠ r) : r = p := by
  have : r ∈ ({p, q} : Finset α) := by rw [h]; simp
  simp only [Finset.mem_insert, Finset.mem_singleton] at this
  rcases this with h' | h'
  · exact h'
  · exact absurd h'.symm hqr

/-- The visits of the lap test. -/
theorem lap_visits (hb : 3 ≤ c.length) {x : V → Option C} (hf : Fails G U L x (lapW c)) :
    (∀ j (hj : j < c.length), ¬ Fill G U L (shift x (c.take (j + 1))) c[j]) ∧
      ∀ i (hi : i + 2 ≤ c.length),
        ¬ Fill G U L (shift x (c ++ c.take (i + 1))) (c[i]'(by omega)) := by
  have hF := (fails_iff x (lapW c)).mp hf
  have hlen := length_lapW c
  constructor
  · intro j hj
    have := hF j (by omega)
    have e1 : (lapW c).take (j + 1) = c.take (j + 1) := by
      show (c ++ c.take (c.length - 1)).take (j + 1) = _
      rw [List.take_append_of_le_length (by omega)]
    have e2 : (lapW c)[j]'(by omega) = c[j] := by
      show (c ++ c.take (c.length - 1))[j]'(by simp; omega) = _
      rw [List.getElem_append_left hj]
    rwa [e1, e2] at this
  · intro i hi
    have := hF (c.length + i) (by omega)
    have e1 : (lapW c).take (c.length + i + 1) = c ++ c.take (i + 1) := by
      show (c ++ c.take (c.length - 1)).take (c.length + i + 1) = _
      rw [List.take_append, List.take_of_length_le (by omega), List.take_take]
      congr 2
      omega
    have e2 : (lapW c)[c.length + i]'(by omega) = c[i]'(by omega) := by
      show (c ++ c.take (c.length - 1))[c.length + i]'(by simp; omega) = _
      rw [List.getElem_append_right (by omega)]
      simp
    rwa [e1, e2] at this

/-- **Lap test.** If the lap test fails, the cycle is odd and the tokens on
`c - c₀` alternate between two distinct colors `α` (odd positions) and
`β` (even positions). -/
theorem lap_alt (hc : IndCyc G c) (hcU : ∀ u ∈ c, u ∈ U) (hd : DegList G U L)
    {x : V → Option C} (hf : Fails G U L x (lapW c)) :
    Odd c.length ∧ ∃ α β : C, α ≠ β ∧
      ∀ k (hk : k < c.length), 1 ≤ k → x c[k] = some (if Even k then β else α) := by
  have hb := hc.three
  have hnd := hc.nodup
  have hdk : ∀ k (hk : k < c.length), (nbr G U c[k]).card ≤ (L c[k]).card :=
    fun k hk => hd _ (hcU _ (List.getElem_mem _))
  obtain ⟨first, second⟩ := lap_visits (U := U) (L := L) hb hf
  have nb : ∀ n (hn : n + 2 < c.length) j (hj : j < c.length),
      G.Adj (c[n + 1]'(by omega)) c[j] ↔ (j = n ∨ j = n + 2) := by
    intro n hn j hj
    rw [hc.adj _ _ (by omega) hj]
    unfold CycAdj
    omega
  -- the first two tokens
  have h1 := first 1 (by omega)
  have hne12 : x (c[1]'(by omega)) ≠ x (c[2]'(by omega)) := by
    have := pair_ne hc hcU (by omega) (by omega) (by omega) (nb 0 (by omega)) (by omega)
      (hdk 1 (by omega)) h1
    rwa [lapA_lt x hnd (by omega) (by omega : 0 < 1), lapA_gt x hnd (by omega : 1 < 2) (by omega)]
      at this
  obtain ⟨α, -, hα⟩ : ∃ a ∈ L c[1], x (c[1]'(by omega)) = some a := by
    have := pair_some hc hcU (by omega) (by omega) ((nb 0 (by omega) 0 (by omega)).mpr (Or.inl rfl))
      (hdk 1 (by omega)) h1
    rwa [lapA_lt x hnd (by omega) (by omega : 0 < 1)] at this
  obtain ⟨β, -, hβ⟩ : ∃ a ∈ L c[1], x (c[2]'(by omega)) = some a := by
    have := pair_some hc hcU (by omega) (by omega) ((nb 0 (by omega) 2 (by omega)).mpr (Or.inr rfl))
      (hdk 1 (by omega)) h1
    rwa [lapA_gt x hnd (by omega : 1 < 2) (by omega)] at this
  -- comparing the two laps at `c[n+1]`
  have cmp : ∀ n (hn : n + 3 ≤ c.length),
      ({x (c[n + 1]'(by omega)), x (c[n + 2]'(by omega))} : Finset (Option C)) =
        {x (c[n + 2]'(by omega)),
          shift x (c ++ c.take (n + 1 + 1)) (c[n + 2]'(by omega))} ∧
      x (c[n + 2]'(by omega)) ≠ shift x (c ++ c.take (n + 1 + 1)) (c[n + 2]'(by omega)) := by
    intro n hn
    have hA := first (n + 1) (by omega)
    have hB := second (n + 1) (by omega)
    have heq := pair_eq hc hcU (by omega) (by omega) (by omega) (nb n (by omega)) (hdk _ (by omega))
      (fun u hu => (lap_out x (fun v hv => List.mem_of_mem_take hv) hu).trans
        (lap_out x (fun v hv => by
          rcases List.mem_append.mp hv with hv | hv
          · exact hv
          · exact List.mem_of_mem_take hv) hu).symm) hA hB
    have hneB := pair_ne hc hcU (by omega) (by omega) (by omega) (nb n (by omega)) (by omega)
      (hdk _ (by omega)) hB
    rw [lapA_lt x hnd (by omega) (by omega : n < n + 1),
      lapA_gt x hnd (by omega : n + 1 < n + 2) (by omega),
      lapB_lt x hnd hb (by omega) (by omega : n < n + 1)] at heq
    rw [lapB_lt x hnd hb (by omega) (by omega : n < n + 1)] at hneB
    exact ⟨heq, hneB⟩
  have rel1 : ∀ n (hn : n + 4 ≤ c.length), x (c[n + 3]'(by omega)) = x (c[n + 1]'(by omega)) := by
    intro n hn
    obtain ⟨heq, hne⟩ := cmp n (by omega)
    rw [lapB_gt x hnd hb (by omega) (by omega : n + 1 < n + 2) (by omega)] at heq hne
    exact cyc_pair_cancel heq hne
  have rel3 : ∀ n (hn : n + 3 = c.length), x (c[1]'(by omega)) = x (c[n + 1]'(by omega)) := by
    intro n hn
    obtain ⟨heq, hne⟩ := cmp n (by omega)
    rw [lapB_last x hnd hb (by omega) (by omega : n + 2 + 1 = c.length)] at heq hne
    exact cyc_pair_cancel heq hne
  -- parity of the tokens
  have par : ∀ m (hm : m < c.length), 1 ≤ m →
      x c[m] = if Even m then x (c[2]'(by omega)) else x (c[1]'(by omega)) := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro hm hm1
      rcases (by omega : m = 1 ∨ m = 2 ∨ 3 ≤ m) with rfl | rfl | h3
      · simp
      · simp
      · obtain ⟨n, rfl⟩ : ∃ n, m = n + 3 := ⟨m - 3, by omega⟩
        rw [rel1 n (by omega), ih (n + 1) (by omega) (by omega) (by omega)]
        have : Even (n + 3) ↔ Even (n + 1) := by
          rw [show n + 3 = (n + 1) + 2 by omega, Nat.even_add]
          simp [even_two]
        simp only [this]
  have hodd : Odd c.length := by
    by_contra hev
    rw [Nat.not_odd_iff_even] at hev
    obtain ⟨n, hn⟩ : ∃ n, n + 3 = c.length := ⟨c.length - 3, by omega⟩
    have h3 := rel3 n hn
    have hev' : Even (n + 1) := by
      rw [← hn, show n + 3 = (n + 1) + 2 by omega, Nat.even_add] at hev
      simpa [even_two] using hev
    rw [par (n + 1) (by omega) (by omega), if_pos hev'] at h3
    exact hne12 h3
  refine ⟨hodd, α, β, fun h => hne12 (by rw [hα, hβ, h]), fun k hk hk1 => ?_⟩
  rw [par k hk hk1]
  split_ifs
  · exact hβ
  · exact hα

/-- After one lap the two colors are interchanged on `c - c₀`; nothing
else changes. -/
theorem lap1_shift (hc : IndCyc G c) {x : V → Option C} {α β : C}
    (hodd : Odd c.length)
    (halt : ∀ k (hk : k < c.length), 1 ≤ k → x c[k] = some (if Even k then β else α)) :
    (∀ k (hk : k < c.length), 1 ≤ k → shift x (lap1 c) c[k] = some (if Even k then α else β)) ∧
      ∀ u, u ∉ c.tail → shift x (lap1 c) u = x u := by
  have hb := hc.three
  have hnd := hc.nodup
  have e : lap1 c = c ++ c.take (0 + 1) := rfl
  rw [e]
  constructor
  · intro k hk hk1
    by_cases hkl : k + 1 < c.length
    · rw [lapB_gt x hnd hb (by omega) (by omega : 0 < k) hkl, halt (k + 1) hkl (by omega)]
      by_cases hev : Even k
      · have : ¬ Even (k + 1) := Nat.even_add_one.not.mpr (not_not.mpr hev)
        simp [hev, this]
      · have : Even (k + 1) := Nat.even_add_one.mpr hev
        simp [hev, this]
    · rw [lapB_last x hnd hb (by omega) (by omega : k + 1 = c.length), halt 1 (by omega) le_rfl]
      have hev : Even k := by
        obtain ⟨m, hm⟩ := hodd
        exact ⟨m, by omega⟩
      simp [hev]
  · intro u hu
    by_cases huc : u ∈ c
    · obtain ⟨a, t, hct⟩ := List.exists_cons_of_ne_nil (List.ne_nil_of_length_pos (by omega) : c ≠ [])
      have hua : u = c[0]'(by omega) := by
        have h0 : c[0]'(by omega) = a := by simp [hct]
        rw [h0]
        rw [hct] at huc hu
        rcases List.mem_cons.mp huc with h | h
        · exact h
        · exact absurd h hu
      rw [hua]
      exact lapB_self x hnd hb (by omega)
    · exact lap_out x (fun v hv => by
        rcases List.mem_append.mp hv with hv | hv
        · exact hv
        · exact List.mem_of_mem_take hv) huc

/-- A failed lap test on a whole induced cycle certifies uncolorability. -/
theorem lap_not_colorable (hc : IndCyc G c) (hcov : ∀ u, u ∈ U ↔ u ∈ c) (hd : DegList G U L)
    {x : V → Option C} (hf : Fails G U L x (lapW c)) : ¬ Colorable G U L := by
  have hb := hc.three
  have hnd := hc.nodup
  have hcU : ∀ u ∈ c, u ∈ U := fun u hu => (hcov u).mpr hu
  obtain ⟨hodd, α, β, hαβ, halt⟩ := lap_alt hc hcU hd hf
  obtain ⟨first, -⟩ := lap_visits (U := U) (L := L) hb hf
  have hL : ∀ k (hk : k < c.length), ∀ col ∈ L c[k], col = α ∨ col = β := by
    intro k hk col hcol
    obtain ⟨u, hu, hzu⟩ := (not_fill_iff.mp (first k hk)) col hcol
    obtain ⟨huU, hadj⟩ := mem_nbr.mp hu
    obtain ⟨m, hm, rfl⟩ := List.mem_iff_getElem.mp ((hcov _).mp huU)
    have hmk : m ≠ k := by
      rintro rfl
      exact hadj.ne rfl
    have key : ∀ j (hj : j < c.length), 1 ≤ j → x c[j] = some col → col = α ∨ col = β := by
      intro j hj hj1 h
      rw [halt j hj hj1] at h
      split_ifs at h
      · exact Or.inr (Option.some.inj h).symm
      · exact Or.inl (Option.some.inj h).symm
    rcases Nat.lt_or_gt_of_ne hmk with hlt | hgt
    · rw [lapA_lt x hnd hk hlt] at hzu
      exact key (m + 1) _ (by omega) hzu
    · rw [lapA_gt x hnd hgt hm] at hzu
      exact key m hm (by omega) hzu
  rintro ⟨σ, hσL, hσp⟩
  have hP : ∀ k (hk : k < c.length), σ c[k] = α ∨ σ c[k] = β :=
    fun k hk => hL k hk _ (hσL _ (hcU _ (List.getElem_mem _)))
  have oth : ∀ y y' : C, (y = α ∨ y = β) → (y' = α ∨ y' = β) → y' ≠ y →
      y' = (if y = α then β else α) := by
    intro y y' hy hy' hne
    rcases hy with rfl | rfl <;> rcases hy' with rfl | rfl
    · exact absurd rfl hne
    · simp
    · simp [hαβ.symm]
    · exact absurd rfl hne
  have oth2 : ∀ y, (y = α ∨ y = β) → (if (if y = α then β else α) = α then β else α) = y := by
    intro y hy
    rcases hy with rfl | rfl
    · simp [hαβ.symm]
    · simp [hαβ.symm]
  have hσ0 := hP 0 (by omega)
  have halt' : ∀ k (hk : k < c.length),
      σ c[k] = if Even k then σ (c[0]'(by omega)) else (if σ (c[0]'(by omega)) = α then β else α) := by
    intro k
    induction k with
    | zero => intro hk; simp
    | succ k ih =>
      intro hk
      have h1 := ih (by omega)
      have h2 : σ c[k + 1] ≠ σ c[k] := fun h =>
        hσp _ (hcU _ (List.getElem_mem _)) _ (hcU _ (List.getElem_mem _)) (hc.adj_succ k hk) h.symm
      have h3 := oth _ _ (hP k (by omega)) (hP (k + 1) hk) h2
      rw [h3, h1]
      by_cases hev : Even k
      · have : ¬ Even (k + 1) := Nat.even_add_one.not.mpr (not_not.mpr hev)
        simp only [hev, this, if_true, if_false]
      · have : Even (k + 1) := Nat.even_add_one.mpr hev
        simp only [hev, this, if_true, if_false]
        exact oth2 _ hσ0
  have hlast := halt' (c.length - 1) (by omega)
  have hev : Even (c.length - 1) := by
    obtain ⟨m, hm⟩ := hodd
    exact ⟨m, by omega⟩
  rw [if_pos hev] at hlast
  exact hσp _ (hcU _ (List.getElem_mem _)) _ (hcU _ (List.getElem_mem _)) hc.adj_last hlast

end Potts.Rotor
