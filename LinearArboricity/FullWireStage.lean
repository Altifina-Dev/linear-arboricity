import LinearArboricity.FullWireJoined
import LinearArboricity.FullWireReplace
import LinearArboricity.FullWirePayments

/-! The choices in §§10 and 11 are simultaneous. In particular every
label is represented, even for the components consisting of just one
expander and its loops. -/

open Finset SimpleGraph Real
open scoped Classical

namespace LinearArboricity.Payment
open Body Scale Waiting Splitting

universe u

variable {V : Type u} [Fintype V]
variable {b : Setup V} {i : b.Time} {s : Position b i.val}
    {A W : Finset (Finset V)} {c : ColorsAt b i s A}
    {z : Moves c W} {R : Moves.Places c}
open Cycles Cycles.StageRanks Cut Cut.Draw Cut.Join FullWire

namespace Route

variable (r : Route z R)

lemma has_port (g : Scale.Growth 60000000 b.d) (h : Picked r)
    (k : b.Ink i) (j : b.BodyID) :
    ∃ x : Port r.P R k, labelOf r.P R k x = j := by
  have hp := (c.frame.shape j).weight_pos b.large
  rw [c.frame.body] at hp
  have hl := c.frame.rank_size.three
  have ht : 1 < L3 b.d := by linarith only [hl]
  have hm : 0 < tau b.d * Body.weight b.d j.val :=
    mul_pos (one_div_pos.mpr (pow_pos (zero_lt_one.trans ht) _)) hp
  have hs := div_lt_self hm (one_lt_pow₀ ht (by decide : 20 ≠ 0))
  have he := (abs_le.mp (r.pool_count h.sums g j k)).1
  have hpos : 0 < (r.pool j k).card := (Nat.cast_pos (α := ℝ)).mp (by linarith only [hs,he])
  obtain ⟨e,he⟩ := card_pos.mp hpos
  obtain ⟨x,y,rfl⟩ : ∃ x y, e = s(x,y) := Sym2.inductionOn e fun x y => ⟨x,y,rfl⟩
  obtain ⟨p,hp,_,_⟩ := (show (Ports.second r.replace j k).Adj x y from mem_edgeFinset.mp he)
  exact ⟨p,hp⟩

structure Circuits (r : Route z R) : Prop where
  joins : Joins z r.J
  unique : ∀ k m x y, s(siteOf r.P R k x,siteOf r.P R k (r.q k x)) =
    s(siteOf r.P R m y,siteOf r.P R m (r.q m y)) → k = m
  component : ∀ k j, ∃ x : Port r.P R k, labelOf r.P R k x = j ∧
    ∀ y, OnCircuit (r.p k) (r.q k) x y ↔
      FullWire.Connected (r.p k) (labelOf r.P R k) j (labelOf r.P R k y)

theorem circuits (g : Scale.Growth 60000000 b.d) (h : Picked r) : Circuits r := by
  refine ⟨r.joins,color_unique r.replace,?_⟩
  intro k j
  obtain ⟨x,rfl⟩ := r.has_port g h k j
  exact ⟨x,rfl,one_circuit (r.paths k).toPairing (r.replace.pair k) (r.replace.circuit k) x⟩

end Route

/-- After a single choice of payments and triples, all the circuits
and all the bounds of `Route.joined_counts` apply to that same route. -/
theorem stage_completion (c : ColorsAt b i s A) (ha : Watch b.d 5 A)
    (hw : Watch b.d 5 W) (ht : b.θ ≤ 1) (he : ExitReady c)
    (g : Scale.Growth 60000000 b.d) (hh : Frame.Adequate.{u} b.d) :
    ∃ z : Moves c W, PaymentBounds z ∧ Protect.Intervals
      (Sum.elim (Sum.elim (b.measure A) (Protect.exterior W)) (colorMeasure c.T))
      b.d 8 z.U ∧ ∃ (R : Moves.Places c) (r : Route z R), Picked r ∧ r.Circuits := by
  obtain ⟨z,hz,hu⟩ := stage_payments c ha hw
  obtain ⟨R,r,hr⟩ := z.pick ht he g hh
  exact ⟨z,hz,hu,R,r,hr,r.circuits g hr⟩

end LinearArboricity.Payment
