import LinearArboricity.CutTransferExitStart

/-!
Each lost starting vertex costs a cancelled tag. All other starting
vertices are images of path ends, of which there are at most two per
exit.
-/

open Finset SimpleGraph Real
open scoped Classical

namespace LinearArboricity.Terminal.Outlet
open Payment Payment.Ends Cycles.StageRanks Directions Scale

universe u

variable {V I : Type u} [Fintype V] [Fintype I] {d k : ℕ} {F : Fin k → SimpleGraph V}
    {R : I → Fin k → V → Finset (Tip F)} {t : I → Fin k → V → ℕ} {j : Fin k}
    {A : Finset I} {v u : V} {x y : Tip F} {l : I}

noncomputable def deleted (t : I → Fin k → V → ℕ)
    (R : I → Fin k → V → Finset (Tip F)) (j : Fin k) (i : I) :=
  univ.filter fun v ↦ (R i j v).card < t i j v

omit [Fintype I] in
lemma deleted_card (t : I → Fin k → V → ℕ) (R : I → Fin k → V → Finset (Tip F))
    (j : Fin k) (i : I) :
    (deleted t R j i).card ≤ ∑ v, (t i j v - (R i j v).card) := by
  calc
    _ = ∑ _v ∈ deleted t R j i, (1:ℕ) := by simp
    _ ≤ ∑ v ∈ deleted t R j i, (t i j v - (R i j v).card) :=
      sum_le_sum fun v hv ↦ Nat.sub_pos_of_lt (mem_filter.mp hv).2
    _ ≤ _ := sum_le_sum_of_subset (subset_univ _)

omit [Fintype I] in
lemma Marking.charge (m : Marking F R t) (j : Fin k) (A : Finset I) (d : ℕ) :
    (starts F t j A d).card ≤
      (∑ i ∈ A, ∑ v, (t i j v - (R i j v).card)) +
        (Cycles.StageRanks.exits (mates F) R (Long F d) j A).card * 2 := by
  let B := pathEnds (Cycles.StageRanks.exits (mates F) R (Long F d) j A)
  let g (x : Tip F) := x.2.1
  have he : starts F t j A d ⊆ A.biUnion (deleted t R j) ∪ B.image g := by
    intro v hv
    by_cases h : v ∈ A.biUnion (deleted t R j)
    · exact mem_union_left _ h
    apply mem_union_right
    have hh : ∃ i ∈ A, 0 < t i j v := by
      by_contra! hh
      have hh' : (∑ i ∈ A, t i j v) = 0 := sum_eq_zero fun i hi ↦ Nat.eq_zero_of_le_zero (hh i hi)
      exact (by decide : (0:ℕ) ≠ 1) (hh'.symm.trans (mem_filter.mp hv).2.1)
    obtain ⟨i,hi,ht⟩ := hh
    have hh : t i j v ≤ (R i j v).card := le_of_not_gt fun he ↦ h
      (mem_biUnion.mpr ⟨i,hi,mem_filter.mpr ⟨mem_univ _,he⟩⟩)
    obtain ⟨x,hx⟩ := card_pos.mp (ht.trans_le hh)
    have hx' := (m.place i j v x hx).2
    exact mem_image.mpr ⟨x,m.exits ⟨i,hi,v,hx⟩ (hx'.symm ▸ hv),hx'⟩
  refine (card_le_card he).trans ((card_union_le _ _).trans ?_)
  exact Nat.add_le_add (card_biUnion_le.trans
    (sum_le_sum (fun i _ ↦ deleted_card t R j i))) (card_image_le.trans (pair_size _))

lemma charge_scale (h : Pool.Large d) :
    L2 d ^ 25 * (d:ℝ)^((1:ℝ)/5) + 2 * (d / L2 d^230) ≤ d / L2 d ^ 227 := by
  have hp := h.regular.pos
  have hd := h.regular.dpos
  have hs : L2 d ^ 255 ≤ (d:ℝ)^((1:ℝ)/5) := by
    apply le_of_pow_le_pow_left₀ (by decide : 5 ≠ 0) (by positivity)
    rw [← pow_mul,← Real.rpow_mul_natCast hd.le,show (1:ℝ)/5*(5:ℕ) = 1 by norm_num,
      Real.rpow_one]
    exact (pow_le_pow_right₀ h.regular.one (by decide : 255 * 5 ≤ 5000)).trans
      (h.separate.trans (Payment.four_le h))
  have he : L2 d ^ 25 * (d:ℝ)^((1:ℝ)/5) ≤ d / L2 d ^ 230 := by
    rw [le_div_iff₀ (by positivity),mul_right_comm,← pow_add]
    refine le_trans (mul_le_mul_of_nonneg_right hs (by positivity)) ?_
    rw [← Real.rpow_add hd]
    exact Real.rpow_le_self_of_one_le h.regular.degree.le (by norm_num)
  have hc : 3 ≤ L2 d^3 :=
    (show 3 ≤ L2 d by linarith only [h.regular.scale]).trans
      (le_self_pow₀ h.regular.one (by decide))
  refine le_trans (show _ ≤ 3 * (d / L2 d^230) by linarith only [he]) ?_
  rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity),mul_comm (3:ℝ),
    mul_assoc,show 230 = 3 + 227 by rfl,pow_add]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hc (by positivity)) hd.le

omit [Fintype I] in
theorem Marking.many (m : Marking F R t) (h : Pool.Large d)
    (hs : (d:ℝ)/L2 d^227 ≤ (starts F t j A d).card)
    (hn : (A.card:ℝ) ≤ L2 d^25)
    (hr : ∀ i ∈ A, ((∑ v, (t i j v - (R i j v).card) : ℕ):ℝ) ≤ (d:ℝ)^((1:ℝ)/5)) :
    (d:ℝ)/L2 d^230 ≤ (Cycles.StageRanks.exits (mates F) R (Long F d) j A).card := by
  have he := hs.trans (Nat.cast_le.mpr (m.charge j A d))
  rw [Nat.cast_add,Nat.cast_sum,Nat.cast_mul,Nat.cast_ofNat] at he
  have hh := sum_le_sum hr
  rw [sum_const,nsmul_eq_mul] at hh
  have hu := hh.trans (mul_le_mul_of_nonneg_right hn (by positivity))
  linarith only [he,hu,charge_scale h]

end LinearArboricity.Terminal.Outlet
