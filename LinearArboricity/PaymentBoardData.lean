import LinearArboricity.PaymentBoardFits

/-! Initial tag books and cumulative transfers at the first
level. All tag counts and both graph accounts are exact. -/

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

lemma data (c : Course b i s A D n) (ho : DirectedSet (b.E i) o)
    (hq : Quota (b.E i) o (b.ks.get i)) :
    Data D (fun j => b.tags j i) b.d n (b.quota i) (b.time i)
      (labels D o) (b.ks.get i) 0 s.X (Waiting.iota b.w)
      (fun _ => edgeList (b.real i)) (fun _ => o) := by
  have hh := fit D o hq
  have hm := number_eq D o ho
  have he := s.subjects c.matches_task
  have hp : (0:ℝ) < b.ks.get i := (pow_pos b.large.pos 10).trans_le
    (Payment.minimum b.large he.minimum)
  refine ⟨hh,Accounts.start (no_loss o c.matches_task),
    Book.start he c.source.balanced hh.enough ?_ hm,FamilyBook.start hp hm,?_⟩
  · intro j v hv
    exact Nat.eq_zero_of_le_zero ((c.source.size j v).trans (degree_out hv).le)
  · intro j g
    simp only [density,hm,toll,Nat.cast_zero,mul_zero,zero_div,add_zero]
    rw [← Body.sum_div,c.matches_task.body,
      div_le_iff₀ (mul_pos (by norm_num) hp)]
    have hl := (s.blocked i.isLt.le j).2 i
    have hu := sum_nonneg (s := s.X) (fun v _ => Nat.cast_nonneg (α := ℝ) (b.tags j i v))
    linarith only [hl,hu]

lemma exposure (s : Position b i.val) (A : Finset (Finset V)) :
    Exposure b.G s.L s.M (b.real i) s.X (b.measure A) (b.amount A)
      b.d 0 s.L s.M s.X (fun _ : UnitGroup.{u} => edgeList (b.real i)) := by
  refine ⟨s.receiver,le_rfl,Subset.refl _,?_,?_,fun _ e => unused (i := i) s e,?_⟩
  · intro j
    simp
  · intro e
    simp [ledger,mem_list]
  · intro j l _ _ _
    exact Subsingleton.elim _ _

end First
end LinearArboricity.Channel
