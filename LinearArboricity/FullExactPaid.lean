import LinearArboricity.FullExactFrame

/-! Instantiation of the filtered matching at an actual paid stage.
The admissible graph is characterized by `Assigned.label_iff`. -/

open Finset SimpleGraph Real
open scoped Classical

namespace LinearArboricity.Payment
open Body Scale Waiting Splitting

universe u

variable {V : Type u} [Fintype V]
variable {b : Setup V} {i : b.Time} {s : Position b i.val}
    {A W : Finset (Finset V)} {v u : V}
    {c : ColorsAt b i s A}
    {z : Moves c W} {R : Moves.Places c}
open Cycles Cycles.StageRanks Cut Cut.Draw Cut.Join

attribute [local instance 2500] Nibble.pointDec Ranks.rankDec

namespace Moves.Assigned

variable (h : z.Assigned R)
include h

lemma post :
    Post c.T (Ends.mates c.F) R b.d (b.quota i) (b.time i) :=
  c.frame.post_payment z.paid.toChosen h.sites h.card

lemma strict :
    LabelFilter c.T (Ends.mates c.F) R b.d (strictLabels c.T c.F R b.d) := by
  haveI : NeZero (b.ks.get i) := ⟨ne_of_gt (Nat.cast_pos.mp c.frame.rank_size.positive)⟩
  exact h.post.strict_filter c.split.degree h.place

theorem match_stage (g : Scale.Growth 60000000 b.d) (hh : Frame.FilterReady.{u} b.d)
    {Z : Type u} [Fintype Z] (tasks : Z → Cut.Draw.Task (Ends.Tip c.F))
    (e : Checked tasks (tau b.d) (width b.d) (width b.d*togetherCost b.d/2)) :
    ∃ (n : ℕ) (a : Fin n → b.BodyID) (l r : Fin n → V) (f : Ends.Tip c.F → Bool)
      (P : Finset (Nibble.Link (Ends.Tip c.F) n)),
      FilteredMatching c.T (Ends.mates c.F) R b.d (b.quota i) (b.time i)
        (strictLabels c.T c.F R b.d) a l r f P ∧ ∀ z, (tasks z).good f :=
  c.frame.match_filtered z.paid.toChosen h.sites h.card h.strict g b.growth hh tasks e

theorem match_exits (g : Scale.Growth 60000000 b.d) (hh : Frame.FilterReady.{u} b.d)
    {D : Finset b.BodyID → Prop} {L : Sym2 (Ends.Tip c.F) → Prop}
    {H : Sym2 (Ends.Tip c.F) → Finset (Sym2 V)}
    (ex : ExitSupply (Ends.mates c.F) R L D b.d) (wi : FixedWindows (Ends.mates c.F) R L H b.d) :
    ∃ (n : ℕ) (a : Fin n → b.BodyID) (l r : Fin n → V) (f : Ends.Tip c.F → Bool)
      (P : Finset (Nibble.Link (Ends.Tip c.F) n)),
      FilteredMatching c.T (Ends.mates c.F) R b.d (b.quota i) (b.time i)
        (strictLabels c.T c.F R b.d) a l r f P ∧
      Sums c.T R z.X b.d (b.time i) f ∧
      (∀ k (S : Finset b.BodyID), S.Nonempty → D S → tau b.d^2*b.d/L2 b.d^230/2 ≤
        ((markedPairs (exits (Ends.mates c.F) R L k S) f).card:ℝ)) ∧
      ∀ w, ((markedPairs (windowsAt (Ends.mates c.F) R L H w) f).card:ℝ) ≤
        4*tau b.d^2*(b.ks.get i) :=
  c.frame.match_filtered_exits z.paid.toChosen h.sites h.card h.strict g b.growth hh ex wi

end Moves.Assigned
end LinearArboricity.Payment
