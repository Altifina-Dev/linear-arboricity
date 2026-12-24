import LinearArboricity.WaitingScoreRows

/-! Scores of all retained samples and the full signed sums for
large expanders fit the same schedule. -/

open Real Finset
open scoped Classical

namespace LinearArboricity.Terminal.Scores
open Fragments TagTest Project Links Scale

universe u

variable {E : Type*} {V J B A : Type u} [Fintype V] [Fintype B]
    [Fintype J] [Fintype A] {T : J → B → V → Finset E}
    {S : Finset (B × V) → A → Finset E} {F : A → Finset J} {g : A → E → ℝ}
    {K d : ℕ} {bigJ : J → Prop} {w : J → ℝ}

abbrev Id (A B : Type u) (bigJ : J → Prop) := A ⊕ ({j : J // bigJ j} × B)

noncomputable def targets (F : A → Finset J) (bigJ : J → Prop) :
    Id A B bigJ → Finset J :=
  Sum.elim F (fun a => {a.1.val})

lemma columns (h : Transfer.Large K d) (hk : Fintype.card B ≤ d)
    (hj : ∀ j, ((univ.filter fun i => j ∈ F i).card : ℝ) ≤ exp (unit d))
    (bigJ : J → Prop) (j : J) :
    ((univ.filter fun i : Id A B bigJ => j ∈ targets F bigJ i).card:ℝ) ≤ exp (unit d ^ 2) := by
  let R := univ.filter (fun i : {j : J // bigJ j} × B => j ∈ ({i.1.val} : Finset J))
  have hr : R.card ≤ d := by
    refine le_trans ?_ hk
    rw [← card_univ]
    refine card_le_card_of_injOn Prod.snd (fun _ _ => mem_univ _) ?_
    intro u hu v hv he
    exact Prod.ext (Subtype.ext ((mem_singleton.mp (mem_filter.mp hu).2).symm.trans
      (mem_singleton.mp (mem_filter.mp hv).2))) he
  have he : (univ.filter fun i : Id A B bigJ => j ∈ targets F bigJ i).card =
      (univ.filter fun i => j ∈ F i).card + R.card := by
    simp only [R,card_filter,Fintype.sum_sum_type,targets,Sum.elim_inl,Sum.elim_inr]
  have hd : (d:ℝ) ≤ exp (unit d) := by
    rw [← Real.log_le_iff_le_exp h.cover.pos]
    linarith only [unit_log h,h.log,mul_nonneg (Nat.cast_nonneg (α := ℝ) K) h.pos.le]
  rw [he,Nat.cast_add]
  refine le_trans (add_le_add (hj j) ((Nat.cast_le.mpr hr).trans hd)) ?_
  have hu : 2*unit d ≤ unit d ^ 2 := by nlinarith only [unit_big h]
  refine le_trans ?_ (Real.exp_le_exp.mpr hu)
  rw [two_mul,exp_add]
  have hb : 2 ≤ exp (unit d) := h.two.trans hd
  nlinarith only [hb]

omit [Fintype A] [Fintype J] in
lemma total_cap (h : Transfer.Large K d)
    (hf : ∀ i, ((F i).card:ℝ) ≤ 2*L2 d^24) (bigJ : J → Prop) (i : A) :
    ∑ j ∈ F i, lastCap d bigJ j ≤ unit d ^ 3 := by
  have hh (j) : lastCap d bigJ j ≤ unit d + 2 := by
    unfold lastCap
    split
    · exact le_add_of_nonneg_left (unit_pos h).le
    · exact add_le_add (degree_bound h (by decide)) le_rfl
  refine le_trans (sum_le_sum (s := F i) (fun j _ => hh j)) ?_
  rw [sum_const,nsmul_eq_mul]
  have ht := unit_big h
  have hu := (hf i).trans (mul_le_mul_of_nonneg_left (degree_bound h (by decide)) (by norm_num))
  calc
    _ ≤ 2*unit d * (2*unit d) := by gcongr; linarith only [ht]
    _ ≤ unit d ^ 3 := by linarith only [unit_gap h 2 3 (by decide),sq_nonneg (unit d)]

end LinearArboricity.Terminal.Scores
