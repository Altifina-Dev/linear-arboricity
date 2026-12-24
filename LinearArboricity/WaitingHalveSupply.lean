import LinearArboricity.WaitingHalveDown

/-! Convert the level of cost two to the input of the terminal
split, including its side difference history and saved samples. -/

open Finset SimpleGraph Real
open scoped Classical

namespace LinearArboricity.Channel
open Payment Fragments Scale Splitting Terminal Terminal.Project
  Terminal.Links Terminal.Directions Terminal.Sequence Terminal.Free.Slots

universe u

variable {V : Type u} [Fintype V] {b : Setup V} {i : b.Time} {s : Position b i.val}
    {A : Finset (Finset V)} {D : b.Tasks i} {k r n m z c : ℕ}
    {I U : Type u} [Fintype I] [Fintype U]

namespace Activated

noncomputable def supply (p : Activated b i s A D 2 r z I U) (h : Endgame.Parameters b) :
    Endgame.Supply b i s A D ⌊L2 b.d^25⌋₊ I U (Query I b.G D b.d ((1+b.θ/2)*b.d)) := by
  have hh := (stages_depth p.depth (by decide)).2.1
  have hr : (r:ℝ) ≤ 10*log b.d := by linarith only [hh,b.transfer.log]
  have hz : (z:ℝ) ≤ 9*b.C*log b.d := by
    linarith only [hh,Nat.cast_le (α := ℝ) |>.mpr p.transfer,b.transfer.log,
      mul_le_mul_of_nonneg_right b.low b.transfer.pos.le]
  have hhist := p.expenses.history p.left p.right h.transfer.one
    (b.scales.base i.val).positive_cost h.constant hr
  refine ⟨p.course,p.H,p.M,p.X,p.L,p.S,p.T,p.p,p.labels.tags,assigned p.labels.location p.part,
    p.labels.flag,locations p.T p.sample,blocksAt p.labels.tags,selected,r,z,
    Channel.toll b.d (Waiting.iota b.w/2) r,Endgame.steps b hr,Endgame.rounds b hz,
    ?_,p.labels.distinct,p.labels.position,hhist,?_,?_,Endgame.toll_margin b hr,p.exposed,
    p.eligible,p.present,p.girth,p.sparse,p.windows,?_,?_,p.saved.reserved⟩
  · simpa only [Nat.cast_ofNat] using p.room
  · rw [p.labels.counts]
    simpa only [Nat.cast_ofNat] using p.book
  · rw [p.labels.counts]
    simpa only [Nat.cast_ofNat] using p.waste
  · exact (p.within _ (fun _ => rfl)).fits
  · have hi : Fintype.card I ≤ b.d :=
      (Nat.le_mul_of_pos_right _ (by decide : 0 < 2)).trans (p.volume.le.trans (b.stages i))
    exact p.saved.samples (s.subjects p.course.matches_task) h.transfer le_rfl
      (fun v => b.degree v) hi (limit h) (residual_final b.large h.transfer)
      (fun _ => rfl) p.labels.position

end Activated
end LinearArboricity.Channel
