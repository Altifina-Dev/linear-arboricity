import LinearArboricity.CountTests

/-! The two signs of a change preserve the same cut tests. -/

open Finset
open scoped Classical

namespace LinearArboricity.Fragments
open TagTest Scale Payment

universe u

variable {V J I W : Type u} [Fintype V] [Fintype J] [Fintype I] [Fintype W]
    {E : Type*} {T : J → I → V → Finset E} {name : E → W} {bit : E → Bool}
    {x : W → Bool} {N k q t : ℝ} {d K n : ℕ} {D : J → Task V K} {X : Finset V}
    {A : J → I → V → ℕ} {B : J → I × Bool → V → ℕ}

omit [Fintype J] in
theorem Counts.cuts (h : Counts T name bit x A B)
    (a : LevelTests D d q t k X T name bit x)
    (j : J) (i : I) (b r : Bool) :
    Cut.Tests (matrix (D j) d t r) (L3 d ^ 9) t (Cut.testRange (D j).J d t)
      (fun v => density B (k/2) j (i,b) v.val - density A k j i v.val) := by
  intro l hl hn g hg
  have hh := a.cuts j i r l hl hn g hg
  simp_rw [h.change]
  cases b
  · simpa [sign,sum_neg_distrib] using hh
  · simpa [sign] using hh

theorem density_bound {n : ℕ} (hk : 0 < k) (hn : (n:ℝ) ≤ 2*k) :
    0 ≤ (n:ℝ) / (2*k) ∧ (n:ℝ) / (2*k) ≤ 1 :=
  ⟨by positivity, (div_le_iff₀ (by positivity)).mpr (by rwa [one_mul])⟩

open SimpleGraph

attribute [local instance 2500] Body.adjDec

theorem col_sum (Q : SimpleGraph V) (Y Z : Finset V) (p u : V → ℝ)
    (v : ↥Z) (h : Q.neighborFinset v.val ⊆ Y) (t : ℝ) :
    ∑ y, Cut.array Q Y Z p t y v * u y.val =
    (∑ y, TagTest.restrict (Q.neighborFinset v.val) (fun z => 1/p z) y * u y) /
      (t*p v) := by
  let g y := TagTest.restrict (Q.neighborFinset v.val) (fun z => 1/p z) y * u y
  have he : ∑ y, g y = ∑ y ∈ Y, g y := by
    symm
    apply sum_subset (subset_univ Y)
    intro y _ hy
    have hh : y ∉ Q.neighborFinset v.val := fun hw => hy (h hw)
    simp only [g,TagTest.restrict,if_neg hh,zero_mul]
  change _ = (∑ y, g y) / _
  rw [he,← sum_attach Y g,Body.sum_div]
  apply sum_congr rfl
  intro y _
  by_cases ha : Q.Adj y.val v.val
  · simp only [Cut.array,if_pos ha,g,TagTest.restrict,mem_neighborFinset,if_pos ha.symm]
    simp only [div_eq_mul_inv,mul_inv]
    ring
  · have hb : ¬Q.Adj v.val y.val := fun hh => ha hh.symm
    simp [Cut.array,ha,g,TagTest.restrict,hb]

end LinearArboricity.Fragments
