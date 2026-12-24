import LinearArboricity.FullScopeCost

/-! The additional loss above cost two is absorbed by one absolute constant. -/

open Real Finset SimpleGraph
open scoped Classical

namespace LinearArboricity.Terminal.Project
open Payment Fragments Links Scale Body Scores Outlet

universe u

variable {V J W A : Type u} [Fintype W] [Fintype J] [Fintype V] [Fintype A]
    {I : Type*} [Fintype I] {tags : J → W → V → Finset I}
    {T Z : Finset (W × V)} {k d K : ℕ} {j : J} {task : J → Task V k}
    {B : A → ↥T → Finset I} {sample : A → Finset ↥T}
    {place : I → (W × V) × Bool} {f z : I → Bool} {s C q t : ℝ}


variable {out : J → Task V k} {a : ℝ} {leaf : Fin k → W} {v : J → W → ℝ}

structure Differences (task : J → Task V k) (v : J → W → ℝ)
    (out : J → Task V k) (leaf : Fin k → W) (d : ℕ) : Prop where
  each : ∀ j, (task j).Small d → ∀ c,
    ((out j).cost c : ℝ) ≤ v j (leaf c) + 60 * log d * baseMass d (task j).J
  small : ∀ j, (task j).Small d →
    (∑ c, ((out j).cost c : ℝ)) ≤ ∑ i, v j i + 60 * log d * baseMass d (task j).J +
      2/L2 d^20 * weight d (task j).J
  big : ∀ j, ¬ (task j).Small d →
    (∑ c, ((out j).cost c : ℝ)) ≤ ∑ i, v j i +
      60 * k * (verts (task j).J).card * (d:ℝ)^(-(5:ℝ)/4)

lemma absorption (hd : 1 ≤ (d:ℝ)) (ha : a ≤ 50 * log d) :
    a / (d:ℝ)^3 ≤ 50 * (d:ℝ)^(-(5:ℝ)/4) := by
  have hp := zero_lt_one.trans_le hd
  calc
    _ ≤ 50 * (d:ℝ) / (d:ℝ)^3 :=
      div_le_div_of_nonneg_right (ha.trans (by linarith only [log_le_sub_one_of_pos hp]))
        (by positivity)
    _ = 50 * (d:ℝ)^(-(2:ℝ)) := by
      rw [Real.rpow_neg hp.le,Real.rpow_two]
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hd (by norm_num))
      (by norm_num)

omit [Fintype J] in
lemma Comparison.differences (h : Comparison task v out leaf d a)
    (hd : 1 ≤ (d:ℝ)) (ha : a ≤ 50 * log d) : Differences task v out leaf d := by
  have ha' (j) : a * baseMass d (task j).J ≤ 60 * log d * baseMass d (task j).J :=
    mul_le_mul_of_nonneg_right (by linarith only [ha,Real.log_nonneg hd])
      (le_trans zero_le_one (le_max_left _ _))
  refine ⟨fun j hj c => (h.each j hj c).trans (add_le_add le_rfl (ha' j)),
    fun j hj => (h.small j hj).trans (add_le_add (add_le_add le_rfl (ha' j)) le_rfl),?_⟩
  intro j hj
  refine (h.big j hj).trans ?_
  rw [add_assoc]
  refine add_le_add le_rfl ?_
  let n : ℝ := (verts (task j).J).card
  have hn : 0 ≤ n := Nat.cast_nonneg _
  have hx := mul_le_mul_of_nonneg_right (absorption hd ha)
    (show 0 ≤ k*n by positivity)
  have hy : 0 ≤ (k:ℝ)*n*(d:ℝ)^(-(5:ℝ)/4) := by positivity
  change a * k * n / (d:ℝ)^3 + k * n * (d:ℝ)^(-(5:ℝ)/4) ≤
    60 * k * n * (d:ℝ)^(-(5:ℝ)/4)
  simp only [div_eq_mul_inv] at hx hy ⊢
  linarith only [hx,hy]

end LinearArboricity.Terminal.Project
