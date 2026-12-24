import LinearArboricity.FullScopeDescent
import LinearArboricity.FullScopeMove
import LinearArboricity.FullScopeAbsorb
import LinearArboricity.WaitingHalveSupply

/-! Side differences, loss on protected measures and exits all
refer to the same final division. -/

open Finset SimpleGraph Real
open scoped Classical

namespace LinearArboricity.Channel
open Payment Fragments Scale Splitting Terminal Terminal.Project
  Terminal.Links Terminal.Directions Terminal.Sequence Terminal.Free.Slots

universe u

variable {V : Type u} [Fintype V] {b : Setup V} {i : b.Time} {s : Position b i.val}
    {A : Finset (Finset V)} {D : b.Tasks i} {k r n m z c : ℕ}
    {I U : Type u} [Fintype I] [Fintype U]

open Sockets

variable {σ : Spec V} {S : Bag V}


namespace Activated

variable {R : I → Bag V}


variable [Nonempty V]

set_option maxHeartbeats 1000000 in
theorem cost_two (p : Activated b i s A D 2 r z I U) (h : Endgame.Parameters b)
    (hfit : Located σ S R p.L (marks p.labels) 2) : Outcome p σ S R 8 := by
  have ht : (fun w v => ∑ j, (p.labels.tags j w v).card) = marks p.labels := by
    funext w v
    unfold marks
    rw [← Turn.capacity_total]
    exact sum_congr rfl fun j _ => (pile_size p.labels j w v).symm
  have hf : Located σ S R (p.supply h).L
      (fun w v => ∑ j, ((p.supply h).tags j w v).card) 2 := by
    change Located σ S R p.L (fun w v => ∑ j, (p.labels.tags j w v).card) 2
    rwa [ht]
  obtain ⟨c,F,hc,hF,hd,hcost⟩ := (p.supply h).descend h.one h.transfer hf
  refine ⟨c,F,_,hc,hF,hd,?_⟩
  have hh : (fun j w => |(Terminal.Project.diff
      (bundle p.labels.tags j w) p.labels.flag:ℝ)|) = Turn.skew p.labels := by
    funext j w
    rw [p.labels.diff,Turn.skew,Int.cast_abs]
  rw [← hh]
  exact hcost

theorem report {l : ℕ} (p : Activated b i s A D (2^(l+1)) r z I U)
    (h : Endgame.Parameters b) (hfit : Located σ S R p.L (marks p.labels) (2^(l+1))) :
    Outcome p σ S R (8 + 24*l) := by
  induction l generalizing r I with
  | zero =>
    rw [Nat.cast_zero,mul_zero,add_zero]
    exact p.cost_two h hfit
  | succ l ih =>
    have he : 2 ∣ 2^(l+1) := by rw [pow_succ]; exact dvd_mul_left _ _
    revert hfit p
    rw [pow_succ' 2 (l+1)]
    intro p hfit
    obtain ⟨q,R',hr,hu⟩ := p.down_report h (by positivity) he hfit
    rw [Nat.cast_succ,mul_add,mul_one,← add_assoc]
    exact hu _ (ih q hr)

theorem final_split (p : Activated b i s A D k r z I U) (h : Endgame.Parameters b)
    (hk : Stage.Dyadic k) (hc : 2 ≤ k) (hfit : Located σ S R p.L (marks p.labels) k) :
    ∃ (c : ColorsAt b i s A) (F : b.Ink i → Bag V) (leaf : b.Ink i → I), ExitReady c ∧
      Located σ S F c.F (fun t v => ∑ j, (c.T j).tag t v) 1 ∧
      Endgame.Descent p.L p.labels.tags p.X R c F leaf k ∧
      Differences D (Turn.skew p.labels) c.T leaf b.d := by
  obtain ⟨l,rfl⟩ := hk
  cases l with
  | zero => norm_num at hc
  | succ l =>
    obtain ⟨c,F,leaf,hc',hf,hx,hs⟩ := p.report h hfit
    refine ⟨c,F,leaf,hc',hf,hx,hs.differences h.transfer.one ?_⟩
    have hh := p.depth
    rw [mul_comm] at hh
    have hu := (stages_depth hh (by positivity)).2.1
    rw [Nat.cast_succ] at hu
    linarith only [hu,h.transfer.pos]

end Activated

end LinearArboricity.Channel
