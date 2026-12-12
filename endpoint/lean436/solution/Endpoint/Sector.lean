import Endpoint.PairBasis
import Endpoint.TripleSpare

/-! # The pinned space with a fixed exterior to a palette -/

open Finset ColoringFiveQuarters Endpoint.Pinning Endpoint.Forest

namespace Endpoint.Palette

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]
  (G : SimpleGraph V) [DecidableRel G.Adj] (L : V → Finset ℕ)
  (s : Finset V) (σ : V → ℕ) (T : Finset ℕ) (e : V → Option ℕ)

omit [Fintype V] in
def extKey (x : V → ℕ) : V → Option ℕ :=
  fun i => if i ∈ s ∧ x i ∈ T then none else some (x i)

def sector : Finset ↥(pinned G L s σ) := univ.filter fun x => extKey s T x.val = e

def modes : Finset (Walsh.Mode (B G L s σ)) := by
  classical
  exact univ.filter fun k => pair k ⊆ T ∧ extKey s T k.1.val.1 = e

def psi (k : ↥(modes G L s σ T e)) (x : ↥(sector G L s σ T e)) :=
  Walsh.rows (B G L s σ) k.val x.val

variable {G L s σ T e}

lemma mem_sector {x : ↥(pinned G L s σ)} :
    x ∈ sector G L s σ T e ↔ extKey s T x.val = e := by simp [sector]

lemma mem_modes {k : Walsh.Mode (B G L s σ)} :
    k ∈ modes G L s σ T e ↔ pair k ⊆ T ∧ extKey s T k.1.val.1 = e := by
  classical
  simp [modes]

lemma orient_key {j : Cube.J G L s σ}
    (hp : ({j.val.2.1, j.val.2.2} : Finset ℕ) ⊆ T) (t : Cube.I G L s σ j → Bool) :
    extKey s T (Cube.orient t) = extKey s T j.val.1 := by
  funext i
  by_cases hi : ∃ D : Cube.I G L s σ j, i ∈ D.val
  · obtain ⟨D, hi⟩ := hi
    have hx := ((Cube.act D).2.2.1 i hi).1
    have h₁ : j.val.1 i ∈ T := hp (by simpa using hx)
    have h₂ : Cube.orient t i ∈ T := hp (by simpa using (Cube.in_pair t i).mpr hx)
    simp [extKey, (Cube.act D).1 hi, h₁, h₂]
  · push Not at hi
    simp only [extKey, Cube.outside t hi]

lemma row_key {k : Walsh.Mode (B G L s σ)} {x : ↥(pinned G L s σ)}
    (hp : pair k ⊆ T) (hne : Walsh.rows (B G L s σ) k x ≠ 0) :
    extKey s T x.val = extKey s T k.1.val.1 := by
  obtain ⟨t, ht, _⟩ := exists_ne_zero_of_sum_ne_zero hne
  rw [← (mem_filter.mp ht).2]
  exact orient_key (j := k.1) hp t

lemma row_zero {k : Walsh.Mode (B G L s σ)} {x : ↥(pinned G L s σ)}
    (hk : k ∈ modes G L s σ T e) (hx : x ∉ sector G L s σ T e) :
    Walsh.rows (B G L s σ) k x = 0 := by
  obtain ⟨hp, he⟩ := mem_modes.mp hk
  exact by_contra fun h => hx (mem_sector.mpr ((row_key hp h).trans he))

end

end Endpoint.Palette
