import LinearArboricity.WaitingBlocksFee

/-! Side differences of the active original tags, after discarding
the two auxiliary positions of each permitted defect. -/

open Real Finset SimpleGraph
open scoped Classical

namespace LinearArboricity.Terminal.Project
open Transfer Sequence Directions Trace Links Signs Free.Slots

universe u

variable {V U A J W : Type u} {I : Type*} [Fintype V] [Fintype I] [Fintype U]
    [Fintype W] {G F : SimpleGraph V} {T Z : Finset V} {p : V → V → Bool}
    {Q : Finset (Option U)} {D : Input V I U} {s : Sym2 V → Bool}
    {S : Free.Slots F s} {y : V → Bool}
    {pos : D.Choice G T p Q → Position V (Extra Q)}
    {β ε : ℝ} {d k m : ℕ} {group : U → W} {P : U → J} {w : J → ℝ}
    {score : A → ↥T → ℝ} {sample : A → Finset ↥T}
    {label : Piece V (Extra Q) → Label (Piece V (Extra Q))}
    {sign : Piece V (Extra Q) → Bool}

structure Fees (W : Type u) [Fintype W] (D : Input V I U) (P : U → J)
    (w : J → ℝ) (m d : ℕ) (β ε : ℝ) (z : I → Bool) : Prop where
  each : ∀ u, charge D.node D.side z u ≤ 2*(blockCost m d (w (P u)):ℤ) + 2
  total : ∀ j, (D.sideLoss P z j:ℝ) ≤
    2*(sumCost W m d (w j):ℝ) + 2*(3*β*(family P j).card + ε)

theorem Awards.fees (h : Awards T score sample P β ε Z Q)
    (hr : Ready S y pos ((D.pad G T p).outlet Q) ((D.pad G T p).coeff Q)
      (divide P group m) (fun b => w b.1) m d label sign)
    (x : Label (Piece V (Extra Q)) → Bool) :
    Fees W D P w m d β ε (fun i => S.colour y label sign x (pos (D.original G T p Q i))) := by
  let z := fun i => S.colour y label sign x (pos i)
  have he (v) := Input.unpad (D := D) (G := G) (T := T) (p := p) (Q := Q) v z
  constructor
  · intro v
    exact (he v).trans (add_le_add (single hr x v) (by split <;> decide))
  · intro j
    have hh := sum_le_sum (s := univ.filter fun v => P v = j) (fun v _ => he v)
    rw [sum_add_distrib,charge_count] at hh
    have h' := hh.trans (add_le_add (combine P group m d w _ (hr.cost x) j) le_rfl)
    unfold Input.sideLoss
    refine le_trans (Int.cast_le.mpr h') ?_
    push_cast
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (h.fee j) (by norm_num))

end LinearArboricity.Terminal.Project
