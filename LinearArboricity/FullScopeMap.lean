import LinearArboricity.FullScopePass
import LinearArboricity.FullLastActivate

/-! Composition of the maps from colors to groups. -/

open Finset SimpleGraph Real
open scoped Classical

namespace LinearArboricity.Payment.Endgame

open Scale Body Waiting Splitting Fragments Terminal Terminal.Project
  Terminal.Links Terminal.Trace Terminal.Directions Terminal.Sequence Terminal.Free.Slots

universe u

variable {V : Type u} [Fintype V] {b : Setup V} {i : b.Time} {s : Position b i.val}
    {A : Finset (Finset V)} {D : b.Tasks i} {k r n m : ℕ}
    {W I U : Type u} [Fintype W] [Fintype I] [Fintype U]

open Channel Sockets


lemma Descent.up
    {L : W → SimpleGraph V} {L' : W × Bool → SimpleGraph V}
    {X : Finset V} {R : W → Bag V} {R' : W × Bool → Bag V}
    {c : ColorsAt b i s A} {F : b.Ink i → Bag V} {leaf : b.Ink i → W × Bool}
    {l : Labels I b.BodyID W V} {w : I → Bool}
    (h : Descent L' (l.branch w).tags X R' c F leaf k)
    (hs : ∀ j, L' j ≤ L j.1) (hr : ∀ j, R' j ⊆ R j.1) :
    Descent L l.tags X R c F (fun a => (leaf a).1) (2*k) := by
  refine ⟨fun t => (h.real t).trans (hs _),?_,?_,
    fun t => (h.sockets t).trans (hr _),h.cost⟩
  · intro f
    refine (h.count (fun t => f t.1)).trans ?_
    rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun j _ => ?_
    rw [Fintype.sum_bool]
    ring
  · intro j v f
    refine (h.totals j v (fun t => f t.1)).trans ?_
    rw [Fintype.sum_prod_type,Labels.branch_tags]
    refine sum_congr rfl fun g _ => ?_
    simp only [Fintype.sum_bool,branchTags,← mul_add]
    exact congrArg (f g * ·) ((add_comm _ _).trans (Balance.piece_count (l.tags j g v) w))

end LinearArboricity.Payment.Endgame
