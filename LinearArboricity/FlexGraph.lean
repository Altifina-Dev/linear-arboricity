import LinearArboricity.CopyGraph

/-! Flexible degrees and the mass of a step to a blocked copy. -/

open Finset Real SimpleGraph
open scoped Classical

namespace LinearArboricity.Splitting
open Diffusion Potential

universe u

variable {V J I : Type u} [Fintype V] [Fintype J] [Fintype I] {F : SimpleGraph V}
    {h n : V → ℝ} {S : V → Finset J} {R : I → Finset J} {D K : ℕ} {a c x : ℝ}

variable {A : V → V → J} {U : Finset V} {T : V → Finset J} {z : J → Bool}

theorem half (hx : 16 ≤ x) (hb : x^1100 ≤ a) : 1 ≤ a/(2*x^500) := by
  have hp : 0 < x := by linarith
  rw [le_div_iff₀ (by positivity),one_mul]
  apply le_trans (mul_le_mul_of_nonneg_right (by linarith : 2 ≤ x) (pow_nonneg hp.le 500))
  rw [← pow_succ']
  exact (pow_le_pow_right₀ (by linarith) (by decide)).trans hb

omit [Fintype I] [Fintype J] in
theorem Names.flexible (a : Names F A S) (d : Transfer.Large K D)
    (hn : ∀ i, log D ^ 1100 ≤ n i) (hs : ∀ i, ((S i).card : ℝ) ≤ n i)
    (ho : Ordinary D n S T R (chance D) z) :
    Flexible (selected F A z) (flex n S z) :=
  ⟨fun i => (half (by linarith only [d.log]) (hn i)).trans (flex_lower d hs ho i),
    a.flex_degree hs z⟩

theorem blocked_fraction {m t h : ℝ} (hx : 16 ≤ x) (hn : 0 ≤ m)
    (hh : m/(2*x^500) ≤ h) (ht : t ≤ m/64) :
    1/x^500*t + copyMargin x m ≤ h/16 := by
  have hp : 0 < x := by linarith
  apply le_trans (b := 1/x^500*(m/64) + m/(2*x^504))
  · exact add_le_add (mul_le_mul_of_nonneg_left ht (by positivity)) le_rfl
  apply le_trans _ (div_le_div_of_nonneg_right hh (by norm_num : (0 : ℝ) ≤ 16))
  have hl : 32 ≤ x^4 := by
    have := pow_le_pow_right₀ (by linarith : 1 ≤ x) (show 2 ≤ 4 by decide)
    nlinarith
  field_simp
  nlinarith only [mul_le_mul_of_nonneg_right hl hn]

omit [Fintype I] [Fintype J] in
theorem Names.blocked (a : Names F A S) (d : Transfer.Large K D)
    (hn : ∀ i, log D ^ 1100 ≤ n i) (hs : ∀ i, ((S i).card : ℝ) ≤ n i)
    (ho : Ordinary D n S T R (chance D) z)
    (ht : ∀ i, ((T i).card : ℝ) ≤ n i/64)
    (hb : ∀ i, ∀ j ∈ U, F.Adj i j → A i j ∈ T i) (i : V) :
    ∑ y ∈ U, walk (selected F A z) (flex n S z) i y ≤ 1/16 := by
  have hp := (a.flexible d hn hs ho).pos i
  rw [walk_sum,inter_comm,← mul_div_assoc,mul_one,div_le_iff₀ hp]
  apply le_trans (a.count z i U (T i) (hb i))
  have hh := (abs_le.mp (ho.1.2 i true)).2
  have hq := blocked_fraction (by linarith only [d.log] : 16 ≤ log D)
    ((Nat.cast_nonneg _).trans (hs i)) (flex_lower d hs ho i) (ht i)
  rw [show share (chance D) true = 1/log D^500 by rfl] at hh
  linarith only [hh,hq]

end LinearArboricity.Splitting
