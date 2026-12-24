import LinearArboricity.Generate

/-! Ear records with specified endpoints. The bound counts a record once
even if several different walks give the same record. -/

open Finset SimpleGraph
open scoped Classical

namespace LinearArboricity.Potential

universe u

variable {V : Type u} [Fintype V] {G : SimpleGraph V} {U : Finset V}
    {x y : V} {D : ℝ} {w : V → V → ℝ} {m : ℕ}

noncomputable def ears (G : SimpleGraph V) (U : Finset V) (w : V → V → ℝ)
    (x y : V) (m : ℕ) :=
  if m = 0 then ∅ else generate G U w m x 1 ∪ generate G U w m y 1

theorem Weights.mem_ears (a : Weights G U w D) (p : G.Walk x y)
    (h : ∀ z ∈ p.support, z ∈ U) (hp : 0 < p.length) :
    record p ∈ ears G U w x y p.length := by
  rw [ears,if_neg hp.ne',mem_union]
  have hh := price_reverse w U a.both p h
  by_cases he : 1 ≤ price w p
  · exact Or.inl (mem_generate p h 1 (by rwa [one_mul]))
  · have hb : 1 ≤ price w p.reverse := by
      by_contra! h'
      have hl := price_nonneg w a.nonneg p
      have ht := mul_le_of_le_one_right hl h'.le
      exact he (hh ▸ ht)
    have hr : ∀ z ∈ p.reverse.support, z ∈ U := by simpa using h
    have hm := mem_generate p.reverse hr 1 (w := w) (by rwa [one_mul])
    right
    simpa only [record_reverse,Walk.length_reverse] using hm

theorem Weights.ears_le (a : Weights G U w D) (hx : x ∈ U) (hy : y ∈ U) (m : ℕ) :
    ((ears G U w x y m).card : ℝ) ≤ (2 * D) ^ m := by
  by_cases hm : m = 0
  · simp [ears,hm]
  rw [ears,if_neg hm]
  have hc := a.generate_le m hx zero_le_one
  have he := a.generate_le m hy zero_le_one
  have hh : (2 : ℝ) ≤ 2 ^ m := by
    simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (Nat.one_le_iff_ne_zero.mpr hm)
  calc
    _ ≤ ((generate G U w m x 1).card : ℝ) + (generate G U w m y 1).card := by
      exact_mod_cast card_union_le _ _
    _ ≤ 2 * D ^ m := by linarith only [hc,he]
    _ ≤ _ := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right hh (pow_nonneg a.positive _)

end LinearArboricity.Potential
