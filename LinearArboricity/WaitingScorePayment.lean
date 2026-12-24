import LinearArboricity.WaitingScoreNominal

/-! Payment history under the nominal capacity. -/

open Real Finset SimpleGraph
open scoped Classical

namespace LinearArboricity.Terminal.Project
open Signs Splitting Links Scale

universe u

variable {V J W : Type u} [Fintype W] [Fintype J] [Fintype V]
    {I : Type*} [Fintype I] {tags : J → W → V → Finset I} {large : J → Prop}
    {f z : I → Bool} {place : I → (W × V) × Bool} {w : J → ℝ} {K k d : ℕ}
    {β ε : ℝ} {j : J}

variable (h : Fees W (prepare tags large place f) Prod.fst (fun j => d*w j) (blockSize d 47) d β ε z)
    (hd : Transfer.Large K d) (hu : Fragments.Distinct tags) (hj : ¬large j)

include h hd hu hj

lemma Fees.branch_nominal (hw : 0 ≤ w j) (i : W) (c : Bool) :
    (|branch (bundle tags j i) f z c|:ℝ) ≤
      |(diff (bundle tags j i) f:ℝ)| + 8*max 1 (w j/d) := by
  have he := (chosen_active tags large f (j,i) hj).spread z
  have hh := h.local_nominal hd (u := (j,i)) hw
  change (activeError (atHub (chosen_at tags large f) (j,i)) f z:ℝ) ≤ _ at hh
  rw [chosen_hub hu] at hh
  have ht : |branch (bundle tags j i) f z c| ≤ |diff (bundle tags j i) f| +
      activeError (chosen tags large f (j,i)) f z := by
    refine le_trans ?_ he
    cases c
    · exact le_add_of_nonneg_left (abs_nonneg _)
    · exact le_add_of_nonneg_right (abs_nonneg _)
  rw [← Int.cast_abs]
  refine le_trans (Int.cast_le.mpr ht) ?_
  rw [Int.cast_add,Int.cast_abs]
  exact add_le_add le_rfl hh

lemma Fees.sum_nominal (hw : (d:ℝ) ≤ L2 d ^ 24 * w j)
    (hp : β ≤ 1/L2 d^100) (he : ε ≤ d/L2 d^100)
    (hk : Fintype.card W ≤ d) :
    (∑ i, ∑ c, (|branch (bundle tags j i) f z c|:ℝ)) ≤
      (∑ i, |(diff (bundle tags j i) f:ℝ)|) + 2/L2 d^20*w j := by
  have hn : (univ.filter fun u : J × W => u.1 = j).card ≤ d := (sheet_count j).trans_le hk
  have hh := h.total_nominal hd hw hp he hk hn
  rw [Input.sideLoss,sheet_sum,Int.cast_sum] at hh
  simp only [prepare,chosen_hub hu] at hh
  refine le_trans ?_ (add_le_add le_rfl hh)
  rw [← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  have hu := (chosen_active tags large f (j,i) hj).spread z
  simp only [Fintype.sum_bool,← Int.cast_abs,← Int.cast_add]
  exact Int.cast_le.mpr hu

end LinearArboricity.Terminal.Project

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

theorem Matches.nominal (h : Matches task tags j order f z)
    (hd : Transfer.Large K d) (hu : Fragments.Distinct tags)
    (fees : Fees W (prepare tags large place f) Prod.fst (fun j => d*w j) (blockSize d 47) d β ε z)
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
      refine (fees.branch_nominal hd hu hsmall hpos i b).trans (add_le_add le_rfl ?_)
      rw [hw hj]
      exact mul_le_mul_of_nonneg_right hcomp (zero_le_one.trans hmass)
    · rw [h.total hu]
      have hh := fees.sum_nominal hd hu hsmall hu' hp he hk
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
