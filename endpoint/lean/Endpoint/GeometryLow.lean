import Endpoint.Geometry

/-! # Low-degree singletons in the auxiliary partition

For a singleton with few singleton neighbors and few neighbors in each
island, its link has low edge density. Every row in an auxiliary island
has a dense link, so the coarse palette estimate applies to this site.
-/

namespace Endpoint.Geometry

open Finset
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {q t a z : ℝ} {I : Finset V}

lemma degree_partition (A B : Finset V) (x : V) :
    degreeIn G A x = degreeIn G (A ∩ B) x + degreeIn G (A \ B) x := by
  unfold degreeIn
  rw [← inter_assoc, show G.neighborFinset x ∩ (A \ B) = (G.neighborFinset x ∩ A) \ B
    by ext; simp [and_assoc], split_size]

lemma edges_partition (A B C : Finset V) :
    edges G A C = edges G (A ∩ B) C + edges G (A \ B) C :=
  (sum_inter_add_sum_sdiff A B _).symm

lemma link_split (A B : Finset V) :
    edges G A A = edges G (A ∩ B) (A ∩ B) + edges G (A \ B) (A ∩ B) + edges G (A \ B) A := by
  rw [edges_partition A B A, edges_comm G (A ∩ B), edges_partition A B]

variable {s : V}

theorem Partition.low_link (h : Partition G q t a I) (hd : Bounded G q)
    (p : Scale q t a) (hs : s ∈ weak G q t a I)
    (hl : degreeIn G (leftover G q t a I) s < z * q) :
    edges G (G.neighborFinset s) (G.neighborFinset s) ≤
      (1 / 100 + 2 * a + z ^ 2) * q ^ 2 := by
  let A := G.neighborFinset s
  let S := leftover G q t a I
  have hs' : ∀ v ∈ I, degreeIn G (island G q t a v) s < q / 100 := (mem_filter.mp hs).2
  have hrow : ∀ x ∈ A \ S, degreeIn G (A ∩ S) x + degreeIn G A x ≤
      (1 / 100 + 2 * a) * q := by
    intro x hx
    have hn : x ∉ leftover G q t a I := (mem_sdiff.mp hx).2
    rw [mem_leftover] at hn
    push Not at hn
    obtain ⟨v, hv, hxv⟩ := hn
    let Y := island G q t a v
    have hY : degreeIn G Yᶜ x ≤ a * q := ((h.rows v hv).2.2 x hxv).2
    have h₁ : degreeIn G (A ∩ S) x ≤ a * q := by
      apply le_trans _ hY
      apply degreeIn_mono
      exact fun y hy => mem_compl.mpr (mem_leftover.mp (mem_inter.mp hy).2 v hv)
    have h₂ : degreeIn G (A \ Y) x ≤ a * q :=
      (degreeIn_mono G (fun y hy => mem_compl.mpr (mem_sdiff.mp hy).2) x).trans hY
    have h₃ : size (A ∩ Y) < q / 100 := hs' v hv
    rw [degree_partition A Y x]
    linarith only [h₁, h₂, h₃, degreeIn_le G (A ∩ Y) x]
  have hbound : edges G (A \ S) (A ∩ S) + edges G (A \ S) A ≤
      size (A \ S) * ((1 / 100 + 2 * a) * q) := by
    simpa [edges, size, sum_add_distrib] using sum_le_sum hrow
  have hsize : size (A \ S) ≤ q :=
    (size_mono (sdiff_subset.trans (subset_insert s A))).trans (hd.closed_le s)
  have hq := p.qpos
  have ha := p.apos
  have hrest := hbound.trans (mul_le_mul_of_nonneg_right hsize (by positivity))
  have hsmall : size (A ∩ S) ≤ z * q := hl.le
  have hss := (edges_upper G (A ∩ S) (A ∩ S)).trans
    (mul_self_le_mul_self (size_nonneg _) hsmall)
  change edges G A A ≤ _
  rw [link_split A S]
  linarith only [hss, hrest]

lemma Partition.row_link (h : Partition G q t a I) (hq : 100 ≤ q)
    (ha : a ≤ 1 / 100) {v : V} (hv : v ∈ I) (hs : s ∈ island G q t a v) :
    q ^ 2 / 2 < edges G (G.neighborFinset s) (G.neighborFinset s) := by
  let Y := island G q t a v
  let A := G.neighborFinset s ∩ Y
  have hq0 : 0 < q := by linarith
  have ht := mul_le_mul_of_nonneg_right ha hq0.le
  have hm : 9 * q / 10 ≤ size A := by
    change 9 * q / 10 ≤ degreeIn G (island G q t a v) s
    linarith only [hq, ht, (h.rows v hv).1, ((h.rows v hv).2.2 s hs).1]
  have hr : ∀ x ∈ A, 4 * q / 5 ≤ degreeIn G A x := by
    intro x hx
    have hy : x ∈ Y := (mem_inter.mp hx).2
    have hdeg : size Y - 1 - degreeIn G Y x ≤ 2 * a * q :=
      ((h.rows v hv).2.2 x hy).1
    have hsp := degree_partition (G := G) Y A x
    have hsize := split_size Y A
    have hsub : A ⊆ Y := inter_subset_right
    rw [inter_eq_right.mpr hsub] at hsp hsize
    linarith only [hq, ht, hm, hdeg, hsp, hsize, degreeIn_le G (Y \ A) x]
  have he : size A * (4 * q / 5) ≤ edges G A A := by
    simpa [size, edges] using sum_le_sum hr
  have hsub : A ⊆ G.neighborFinset s := inter_subset_left
  apply lt_of_lt_of_le _ ((edges_mono_left G hsub A).trans (edges_mono_right G _ hsub))
  linarith only [he, mul_le_mul_of_nonneg_right hm (show 0 ≤ 4 * q / 5 by positivity), sq_pos_of_pos hq0]

/-- The auxiliary partition may use an unrelated seed threshold and unrelated cores. -/
theorem Partition.low_auxiliary {u b : ℝ} {J : Finset V}
    (h : Partition G q t a I) (haux : Partition G q u b J)
    (hd : Bounded G q) (p : Scale q t a) (hq : 100 ≤ q)
    (hb : b ≤ 1 / 100) (hz : 0 < z) (hz' : z ≤ 1 / 10)
    (hs : s ∈ weak G q t a I)
    (hl : degreeIn G (leftover G q t a I) s < z * q) :
    s ∈ leftover G q u b J := by
  have hc : 1 / 100 + 2 * a + z ^ 2 < 1 / 2 := by
    nlinarith only [p.small, mul_self_le_mul_self hz.le hz']
  have hu := (h.low_link hd p hs hl).trans_lt
    (mul_lt_mul_of_pos_right hc (sq_pos_of_pos p.qpos))
  apply mem_leftover.mpr
  intro v hv hx
  linarith only [hu, haux.row_link hq hb hv hx]

end
end Endpoint.Geometry
