import LinearArboricity.WaitingSideTask
import LinearArboricity.PaymentTrace

/-! The terminal side estimates suffice for the last step of
the payment charge history. A trace of signed side differences
is needed only down to the groups of cost two. -/

open Real Finset SimpleGraph
open scoped Classical

namespace LinearArboricity.Terminal.Project
open Payment Signs Splitting Links Scale

universe u

variable {V J W : Type u} [Fintype W] [Fintype J] [Fintype V]
    {I : Type*} [Fintype I] {tags : J → W → V → Finset I}
    {f z : I → Bool} {k d K g l : ℕ} {j : J} {task : Task V k}
    {order : W × Bool ≃ Fin k} {large : J → Prop} {place : I → (W × V) × Bool}
    {w : J → ℝ} {β ε s C m D : ℝ}

noncomputable def parent (tags : J → W → V → Finset I) (f : I → Bool)
    (j : J) (e : Fin g ≃ W) (i : Fin g) := (diff (bundle tags j (e i)) f:ℝ)

theorem Matches.charges (h : Matches task tags j order f z)
    (hd : Transfer.Large K d) (hu : Fragments.Distinct tags)
    (fees : Fees W (prepare tags large place f) Prod.fst w (blockSize d 47) d β ε z)
    (hp : β ≤ 1/L2 d^100) (he : ε ≤ d/L2 d^100)
    (hk : Fintype.card W ≤ d) (hk' : Fintype.card W * (2:ℝ) = k)
    (e : Fin g ≃ W)
    (history : Payment.Trace (parent tags f j e) univ 0 l m D)
    (hlen : (l:ℝ) ≤ C * log d) (hm : m ≤ C * log d * baseMass d task.J)
    (hs : task.Small d → D ≤ C * (k * Body.weight d task.J / (d * s) + 1))
    (hl : ¬task.Small d → D ≤ C * k)
    (hc : 1 ≤ C) (hlarge : large j ↔ ¬task.Small d)
    (hw : task.Small d → w j = Body.weight d task.J)
    (hw' : task.Small d → (d:ℝ) ≤ L2 d ^ 24 * w j)
    (ht : large j → ∀ i, |Scores.error (bundle tags j i) (Project.signed f) z| ≤
      (Body.verts task.J).card * (d:ℝ)^(-(5:ℝ)/4)) :
    task.Charges d s C := by
  let leaf := fun c => e.symm (order.symm c).1
  refine ⟨g,l,parent tags f j e,leaf,m,D,history,hlen,hm,?_,?_⟩
  · intro hj
    have hu' := hw' hj
    have hpos : 0 ≤ w j :=
      (pos_of_mul_pos_right ((zero_lt_one.trans_le hd.one).trans_le hu')
        (pow_nonneg (by linarith only [big hd]) _)).le
    have hsmall : ¬large j := fun hh => hlarge.mp hh hj
    have hcomp : 8 ≤ C * log d :=
      (by linarith only [hd.log] : 8 ≤ log d).trans (le_mul_of_one_le_left hd.pos.le hc)
    have hmass : 1 ≤ baseMass d task.J := le_max_left _ _
    refine ⟨hs hj,?_,?_⟩
    · intro c
      obtain ⟨⟨i,b⟩,rfl⟩ := order.surjective c
      rw [h.cost hu]
      simp only [parent,leaf,Equiv.symm_apply_apply,Equiv.apply_symm_apply]
      refine (fees.branch_le hd hu hsmall hpos i b).trans (add_le_add le_rfl ?_)
      rw [hw hj]
      exact mul_le_mul_of_nonneg_right hcomp (zero_le_one.trans hmass)
    · rw [h.total hu]
      have hh := fees.sum_le hd hu hsmall hu' hp he hk
      rw [hw hj] at hh
      refine hh.trans (add_le_add ?_ le_rfl)
      have heq : ∑ i, |parent tags f j e i| = ∑ i, |(diff (bundle tags j i) f:ℝ)| :=
        Equiv.sum_comp e (fun i => |(diff (bundle tags j i) f:ℝ)|)
      rw [heq]
      exact le_add_of_nonneg_right (mul_nonneg (by linarith only [hcomp]) (zero_le_one.trans hmass))
  · intro hj
    refine ⟨hl hj,?_⟩
    rw [h.total hu]
    refine (large_sum (ht (hlarge.mpr hj)) hk').trans (add_le_add ?_ ?_)
    · exact (Equiv.sum_comp e (fun i => |(diff (bundle tags j i) f:ℝ)|)).symm.le
    · rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_mul_of_one_le_left (Nat.cast_nonneg _) hc)
          (Nat.cast_nonneg _)) (by positivity)

end LinearArboricity.Terminal.Project
