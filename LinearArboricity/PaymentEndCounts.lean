import LinearArboricity.PaymentEndSupply

/-! Mapping the terminal sign vector to exact child counts.
The old and new counts have the same indices as the tag book,
while the physical tasks use the prescribed color order. -/

open Finset SimpleGraph Real
open scoped Classical

namespace LinearArboricity.Payment.Endgame

open Scale Body Waiting Splitting Fragments Terminal Terminal.Project
  Terminal.Links Terminal.Trace Terminal.Directions Terminal.Sequence Terminal.Free.Slots

universe u

variable {V : Type u} [Fintype V] {b : Setup V} {i : b.Time} {s : Position b i.val}
    {A : Finset (Finset V)} {D : b.Tasks i} {k r n m : ℕ}
    {W I U : Type u} [Fintype W] [Fintype I] [Fintype U]

namespace Supply

variable (p : Supply b i s A D n W I U) {z : I → Bool} {Y : Finset V}
    {order : W × Bool ≃ b.Ink i}

noncomputable def after (z : I → Bool) (j : b.BodyID) (c : W × Bool) (v : V) :=
  ((p.tags j c.1 v).filter fun a => z a = c.2).card

noncomputable abbrev task (order : W × Bool ≃ b.Ink i) (z : I → Bool) :=
  retag D p.tags order z

abbrev FinalBook (z : I → Bool) :=
  Book D (fun j => b.tags j i) b.d (b.quota i) (b.time i) (p.after z) 1 (p.r+1)

lemma count (order : W × Bool ≃ b.Ink i) (z : I → Bool) (j : b.BodyID) (c : W × Bool) (v : V) :
    (p.task order z j).tag (order c) v = p.after z j c v := by
  rcases c with ⟨w,a⟩
  exact retag_count D p.tags order z j w a v

lemma totals (order : W × Bool ≃ b.Ink i) (z : I → Bool) (j : b.BodyID) (v : V) :
    ∑ c, (p.task order z j).tag c v = b.tags j i v :=
  (retag_total _ _ _ _ j v).trans (p.book.total _ _)

lemma origin (order : W × Bool ≃ b.Ink i) (z : I → Bool) (j : b.BodyID) :
    (p.task order z j).initial = startDensity (b.ks.get i) (fun j => b.tags j i) j := by
  ext v
  rw [Task.initial,← Nat.cast_sum,p.totals]
  rfl

lemma origin_pair (order : W × Bool ≃ b.Ink i) (z : I → Bool) (j : b.BodyID) (u v : V) :
    (p.task order z j).initialScore u v =
      opening (b.ks.get i) (fun j => b.tags j i) j u v := by
  rw [Task.initialScore,← Nat.cast_sum,← Nat.cast_sum,p.totals,p.totals]
  rfl

lemma pair (order : W × Bool ≃ b.Ink i) (z : I → Bool) (j : b.BodyID) (u v : V) :
    (p.task order z j).joint u v = Fragments.joint (p.after z) 1 j u v := by
  rw [Task.joint,← Equiv.sum_comp order,Body.sum_div]
  simp only [Fragments.joint,TagTest.score,mul_one,p.count]

lemma capacity (order : W × Bool ≃ b.Ink i) (z : I → Bool) (F : b.Batch i)
    (h : ∀ c v, (F c).degree v + ∑ j, (p.task order z j).tag c v ≤ 2)
    (j : b.BodyID) (c : b.Ink i) (v : V) : (p.task order z j).tag c v ≤ 2 := by
  have hh := single_le_sum (f := fun l => (p.task order z l).tag c v)
    (fun _ _ => Nat.zero_le _) (mem_univ j)
  exact hh.trans ((Nat.le_add_left _ _).trans (h c v))

lemma enough (order : W × Bool ≃ b.Ink i)
    (h : ∀ j c v, (p.task order z j).tag c v ≤ 2) : Enough (p.after z) (2/2) := by
  intro j c v
  rw [← p.count order]
  norm_num
  exact h _ _ _

lemma same (order : W × Bool ≃ b.Ink i) (z : I → Bool) :
    Payment.Matches (i := i) b.P b.Q s.D (p.task order z) := by
  have m := p.course.matches_task
  exact ⟨m.body,m.left,m.union,m.disjoint,m.free_edges,m.reserve⟩

lemma bound_steps : (↑(p.r+1:ℕ):ℝ) ≤ L3 b.d^9 - 2 := by
  have hh := power_two b.large (by decide : 2 ≤ 5000)
  have he := three_lower b.large
  have hl := b.large.regular.scale.trans he
  have hr := pow_le_pow_right₀ (one_le_two.trans
    ((by norm_num : (2:ℝ) ≤ 16).trans hl)) (by decide : 2 ≤ 9)
  have ht := mul_le_mul_of_nonneg_right hl (zero_le_one.trans (b.large.regular.one.trans he))
  linarith only [p.steps,hh,hl,hr,ht]

lemma cuts (h : p.FinalBook z) (order : W × Bool ≃ b.Ink i) (j : b.BodyID) :
    (p.task order z j).Cuts b.d (b.time i) := by
  intro c A B hu
  obtain ⟨w,rfl⟩ := order.surjective c
  rcases hu with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · have hh := (h.cuts j w true).close p.bound_steps
    simp only [p.count]
    simpa [matrix,panelSide,density,task,retag] using hh
  · have hh := (h.cuts j w false).close p.bound_steps
    simp only [p.count]
    simpa [matrix,panelSide,density,task,retag] using hh

end Supply
end LinearArboricity.Payment.Endgame
