import LinearArboricity.PaymentBoard

/-! The sharper starting value for the blocked mass. Initial tags
are measured in units of twice the group cost, leaving half of
the terminal allowance for losses during splitting. -/

open Finset SimpleGraph Real
open scoped Classical

namespace LinearArboricity.Channel
open Payment Fragments Scale Splitting Transfer Potential Body

universe u

variable {V : Type u} [Fintype V] {b : Setup V} {i : b.Time} {s : Position b i.val}
    {A : Finset (Finset V)} {D : b.Tasks i} {k r n y : ℕ}
    {I U : Type u} [Fintype I] [Fintype U]

namespace First

variable {o : V → V → Bool}

lemma data_sharp (c : Course b i s A D n) (ho : DirectedSet (b.E i) o) :
    Waste D (number (labels D o)) (b.ks.get i) b.d s.X
      (toll b.d (Waiting.iota b.w / 2) 0) := by
  have hp : (0:ℝ) < b.ks.get i := (pow_pos b.large.pos 10).trans_le
    (Payment.minimum b.large (Waiting.cost_lower b.schedule i))
  intro j g
  simp only [density,number_eq D o ho,toll,Nat.cast_zero,mul_zero,zero_div,add_zero]
  rw [← Body.sum_div,c.matches_task.body,
    div_le_iff₀ (mul_pos (by norm_num) hp)]
  linarith only [(s.blocked i.isLt.le j).2 i]

end First

theorem initial_board_sharp (c : Course b i s A D n) :
    ∃ (I U : Type u) (_ : Fintype I) (_ : Fintype U)
      (p : Board b i s A D n (b.ks.get i) 0 0 I U), High p ∧
        Waste D (number p.labels) (b.ks.get i) b.d p.X (toll b.d (Waiting.iota b.w / 2) 0) := by
  obtain ⟨o,ho,hq,he⟩ := First.fresh b i
  let p : Board b i s A D n (b.ks.get i) 0 0 First.UnitGroup (First.Tag b i) :=
    ⟨s.L,s.M,s.X,fun _ => edgeList (b.real i),fun _ => o,First.labels D o,
      First.exposure s A,First.data c ho hq,fun _ => ho.sub (First.real_in b i),
      fun _ => First.real_sub b i,First.left D o,First.right o c.matches_task⟩
  exact ⟨_,_,_,_,p,fun _ => First.stable s he ho hq,First.data_sharp c ho⟩

end LinearArboricity.Channel
