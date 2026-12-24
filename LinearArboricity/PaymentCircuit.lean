import LinearArboricity.PaymentBefore
import LinearArboricity.CycleSets

/-! A cycle after replacement contains every port of each label
it visits. Temporary pairs cannot occur on a saturated component. -/

open Finset SimpleGraph Real
open scoped Classical

namespace LinearArboricity.Payment
open Body Scale Waiting Splitting Cycles Cycles.StageRanks Cut Cut.Draw Cut.Join

universe u

variable {V : Type u} [Fintype V] {k : ℕ}

namespace Ports

variable {U : Type u} [Fintype U] {G H : SimpleGraph V} {s : U → V} {p q : U → U}

structure Completed (H G : SimpleGraph V) (s : U → V) (p q : U → U) : Prop where
  room : Room H s
  pair : PathPairs H s p
  final : Pairing q
  sub : H ≤ G
  edge : ∀ x, G.Adj (s x) (s (q x))
  used : ∀ v, G.degree v ≤ H.degree v + count s v

namespace Completed

variable (h : Completed H G s p q) {z : V} {w : G.Walk z z}
include h

lemma two (v : V) : G.degree v ≤ 2 := (h.used v).trans (h.room v)

lemma paired (hw : w.IsCycle) (x : U) (hx : G.Reachable z (s x)) :
    H.Reachable (s x) (s (p x)) := by
  refine h.room.partner h.pair x fun v hv => le_antisymm (h.room v) ?_
  rw [← Dense.saturated h.two hw (hx.trans (hv.mono h.sub))]
  exact h.used v

lemma together (hw : w.IsCycle) (x y : U) (hx : G.Reachable z (s x))
    (hl : Linked p q x y) : G.Reachable z (s y) := by
  let g (x : U) := decide (G.Reachable z (s x))
  have hp : Stable p g := by
    intro a
    have hh (a) (ha : G.Reachable z (s a)) : G.Reachable z (s (p a)) :=
      ha.trans ((h.paired hw a ha).mono h.sub)
    exact decide_eq_decide.mpr ⟨hh a,fun he => by simpa only [h.pair.inverse a] using hh _ he⟩
  have hq : Stable q g := by
    intro a
    exact decide_eq_decide.mpr ⟨fun he => he.trans (h.edge a).reachable,
      fun he => he.trans (h.edge a).reachable.symm⟩
  exact (decide_eq_decide.mp (hl g hp hq)).mp hx

lemma on_walk (hw : w.IsCycle) (x : U) (hx : G.Reachable z (s x)) :
    s(s x,s (q x)) ∈ w.edges := by
  obtain ⟨r⟩ := hx
  exact walk_subset_cycle h.two hw (r.append (Walk.cons (h.edge x) Walk.nil))
    w.start_mem_support _ (by simp)

end Completed
end Ports
end LinearArboricity.Payment
