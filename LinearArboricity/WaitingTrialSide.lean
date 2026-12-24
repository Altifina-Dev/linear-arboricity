import LinearArboricity.WaitingTrialTags

/-! Restore the original tag sums and remove the auxiliary charges,
one charge per permitted hub. -/

open Real Finset SimpleGraph
open scoped Classical

namespace LinearArboricity.Terminal.Project
open Transfer Sequence Directions Trace Links Signs Free.Slots

universe u

variable {V U A J : Type u} {I : Type*} [Fintype V] [Fintype I] [Fintype U]
    [Fintype A] [Fintype J] {G F : SimpleGraph V} {T Z : Finset V} {p : V → V → Bool}
    {Q : Finset (Option U)} {D : Input V I U} {s : Sym2 V → Bool}
    {S : Free.Slots F s} {y : V → Bool}
    {pos : D.Choice G T p Q → Position V (Extra Q)}
    {β ε : ℝ} {d k : ℕ} {P : U → J} {w : J → ℝ}
    {score : A → ↥T → ℝ} {sample : A → Finset ↥T}
    {label : Piece V (Extra Q) → Label (Piece V (Extra Q))}
    {sign : Piece V (Extra Q) → Bool}

omit [Fintype J] in
lemma charge_count (P : U → J) (Q : Finset (Option U)) (j : J) :
    (∑ v ∈ univ.filter (fun v => P v = j), if some v ∈ Q then (2:ℤ) else 0) =
      2 * ((family P j ∩ Q).card:ℤ) := by
  have he : family P j ∩ Q =
      ((univ.filter fun v => P v = j).filter fun v => some v ∈ Q).image some := by
    ext x
    cases x <;> simp [family,mem_image]
  rw [← sum_filter,he,card_image_of_injective _ (Option.some_injective _),sum_const,
    nsmul_eq_mul,mul_comm]

noncomputable def feeBound (P : U → J) (w : J → ℝ) (k d : ℕ) (β ε : ℝ) (j : J) :=
  2*(Links.fee k (d^3) (blockSize d 50) (w j) (hubThreshold d):ℝ) +
    2*(3*β*(family P j).card + ε)

noncomputable def Input.sideLoss (D : Input V I U) (P : U → J) (z : I → Bool) (j : J) :=
  ∑ v ∈ univ.filter (fun v => P v = j),
    |∑ i ∈ atHub D.node v, value (D.side i)*value (z i)|

omit [Fintype A] [Fintype J] in
theorem Awards.cost (h : Awards T score sample P β ε Z Q)
    (hr : Ready S y pos ((D.pad G T p).outlet Q) ((D.pad G T p).coeff Q) P w k d label sign)
    (x : Label (Piece V (Extra Q)) → Bool) (j : J) :
    (D.sideLoss P (fun i => S.colour y label sign x (pos (D.original G T p Q i))) j:ℝ)
      ≤ feeBound P w k d β ε j := by
  have hh := sum_le_sum (s := univ.filter fun v => P v = j)
    (fun v _ => Input.unpad (D := D) (G := G) (T := T) (p := p) (Q := Q) v
      (fun i => S.colour y label sign x (pos i)))
  rw [sum_add_distrib,charge_count] at hh
  have he := hh.trans (add_le_add (hr.cost x j) le_rfl)
  unfold Input.sideLoss
  refine le_trans (Int.cast_le.mpr he) ?_
  unfold feeBound
  push_cast
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (h.fee j) (by norm_num))

end LinearArboricity.Terminal.Project
