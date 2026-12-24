import LinearArboricity.WaitingScoreAll

/-! Forgetting the particular finite type used for sign labels.
This keeps the verification of one level independent of the
internal representation of a trail and its cut links. -/

open Real Finset SimpleGraph
open scoped Classical

namespace LinearArboricity.Terminal.Project
open Transfer Protect Sequence Directions Trace Links Signs Free.Slots Fragments TagTest Scores

universe u

variable {V J W : Type u} {I : Type*} [Fintype W] [Fintype V] [Fintype I]
    [Fintype J]
    {L : W → SimpleGraph V} {X : Finset V} {d K k : ℕ}
    {p : W × V → W × V → Bool} {tags : J → W → V → Finset I}
    {q t : ℝ} {task : J → Payment.Task V k}

theorem Verified.exists_law {U : Type u} [Fintype U]
    {D : Input (W × V) I U} {P : U → J} {w : J → ℝ} {Q : Finset (Option U)}
    {C : W → Bool → SimpleGraph V} {z : I → Bool} {Z : Finset (W × V)}
    {β ε : ℝ} {large : J → Prop}
    (h : Verified K large L D tags p P w Z Q d k q t β ε task X C z) :
    ∃ (N : Type u) (_ : Fintype N) (name : I → N) (bit : I → Bool) (x : N → Bool),
      Law tags name 2 k (lastCap d large) ((d:ℝ)^K) ∧
      LevelTests task d q t 2 X tags name bit x ∧ ∀ i, z i = (x (name i) == bit i) :=
  ⟨Names W V Q,inferInstance,h.law⟩

end LinearArboricity.Terminal.Project
