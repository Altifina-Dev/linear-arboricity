import LinearArboricity.WaitingScoreHistory

/-! Side differences of colors measured from the actual groups,
without the earlier changes of sides. -/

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

structure Comparison (task : J → Task V k) (v : J → W → ℝ)
    (out : J → Task V k) (leaf : Fin k → W) (d : ℕ) (a : ℝ) : Prop where
  each : ∀ j, (task j).Small d → ∀ c,
    ((out j).cost c : ℝ) ≤ v j (leaf c) + a * baseMass d (task j).J
  small : ∀ j, (task j).Small d →
    (∑ c, ((out j).cost c : ℝ)) ≤ ∑ i, v j i + a * baseMass d (task j).J +
      2/L2 d^20 * weight d (task j).J
  big : ∀ j, ¬ (task j).Small d →
    (∑ c, ((out j).cost c : ℝ)) ≤ ∑ i, v j i +
      a * k * (verts (task j).J).card / (d:ℝ)^3 +
        k * (verts (task j).J).card * (d:ℝ)^(-(5:ℝ)/4)

omit [Fintype A] in
theorem History.compare (h : History task tags f d s C)
    (hd : Transfer.Large K d) (hu : Distinct tags) (hz : Subjects task d q t)
    (hk : Fintype.card W ≤ d) (hk' : Fintype.card W * (2:ℝ) = k)
    (fees : Fees W (prepare tags (isLarge task d) place f) Prod.fst (nominal task d)
      (blockSize d 47) d (activation d) (unit d ^ 90) z)
    (tests : scoreTests (prepare tags (isLarge task d) place f) tags sample B d task f Z z)
    (order : W × Bool ≃ Fin k) :
    Comparison task (fun j i => |(diff (bundle tags j i) f:ℝ)|)
      (retag task tags order z) (fun c => (order.symm c).1) d 8 := by
  have hw (j) : (d:ℝ) ≤ L2 d ^ 24 * weight d (task j).J := by
    rw [mul_comm]
    exact (div_le_iff₀ (pow_pos hz.large.regular.pos _)).mp
      ((hz.sites j).expander.lower hz.large.regular)
  have hw' (j) : 0 ≤ weight d (task j).J :=
    sum_nonneg fun _ _ => share_nonneg hz.large.regular _ _
  have hc (j) := retag_matches (h.left j) (h.right j) order z
  constructor
  · intro j hj c
    obtain ⟨⟨i,b⟩,rfl⟩ := order.surjective c
    rw [(hc j).cost hu,Equiv.symm_apply_apply]
    exact fees.branch_nominal (w := fun l => weight d (task l).J) hd hu
      (show ¬ isLarge task d j from fun hn => hn hj) (hw' j) i b
  · intro j hj
    rw [(hc j).total hu]
    refine le_trans (fees.sum_nominal (w := fun l => weight d (task l).J) hd hu
      (show ¬ isLarge task d j from fun hn => hn hj) (hw j) le_rfl (activation_error hd) hk) ?_
    exact add_le_add (le_add_of_nonneg_right
      (mul_nonneg (by norm_num) (le_trans zero_le_one (le_max_left _ _)))) le_rfl
  · intro j hj
    rw [(hc j).total hu]
    refine le_trans (large_sum (Passed.side tests (show isLarge task d j from hj)) hk') ?_
    rw [← mul_assoc (k:ℝ)]
    exact add_le_add (le_add_of_nonneg_right (by positivity)) le_rfl

end LinearArboricity.Terminal.Project
