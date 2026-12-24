import LinearArboricity.FullExactPaid
import LinearArboricity.FullWireStage

/-! A route for each paid stage whose first matching is chosen in
the exact manuscript graph. The original, larger enumeration is used
only as an index for the unmodified downstream proofs. -/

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

namespace Route

/-- The selected triples are exactly the image of the matching on
the strict labels. The marks are the same in both descriptions. -/
def Exact (r : Route z R) : Prop :=
  ∃ (n : ℕ) (j : Fin n → b.BodyID) (l e : Fin n → V)
    (P : Finset (Nibble.Link (Ends.Tip c.F) n)) (g : Fin n → Fin r.n),
    FilteredMatching c.T (Ends.mates c.F) R b.d (b.quota i) (b.time i)
      (strictLabels c.T c.F R b.d) j l e r.f P ∧
    Reindex j l e r.l r.a r.e g ∧ r.P = renumber g P

variable {r : Route z R}

theorem Exact.first_allowed (h : r.Exact) (j : b.BodyID) (k : b.Ink i) :
    first r.P R j k ≤ strictLabels c.T c.F R b.d j := by
  obtain ⟨_,_,_,_,P,g,hm,_,hr⟩ := h
  rw [hr,renumber_first]
  exact hm.first_subset r.assigned.post _ _

theorem Exact.all_paths (h : r.Exact) (j : b.BodyID) (k : b.Ink i)
    (he : (first r.P R j k).Adj u v) :
    ((univ.filter fun k => Ends.pathWithEnds (c.F k) u v).card : ℝ) ≤
      b.ks.get i / √(L4 b.d) :=
  ((r.assigned.label_iff j u v).mp (h.first_allowed j k he)).2.2

theorem Exact.unused (h : r.Exact) (u : V) :
    ∑ j, ((StageRanks.remainder c.T r.P R j).degree u : ℝ) ≤
      2 * L4 b.d ^ (-(1:ℝ)/300) * b.quota i := by
  obtain ⟨_,_,_,_,P,g,hm,_,hr⟩ := h
  rw [hr]
  refine Eq.trans_le (sum_congr rfl fun j _ => ?_)
    (hm.unused r.assigned.strict r.assigned.post c.frame.rank_size z.paid.inputs.overlap u)
  exact congrArg (fun G : SimpleGraph V => (G.degree u : ℝ))
    (renumber_remainder (g := g) (P := P) c.T R j)

end Route

/- All six port and window tests, the matching and the rejoining
of the remaining ends, for any actual payment and assignment. -/
set_option maxHeartbeats 600000 in
theorem Moves.Assigned.pick_exact (h : z.Assigned R) (ht : b.θ ≤ 1) (he : ExitReady c)
    (g : Scale.Growth 60000000 b.d) (hh : Frame.FilterReady.{u} b.d) :
    ∃ r : Route z R, Picked r ∧ r.Exact := by
  obtain ⟨n,j,l,e,f,P,hm,hs,hex,hw⟩ := h.match_exits g hh (h.supply ht he) h.fixed
  obtain ⟨m,j',l',e',a,ha,hm'⟩ := hm.stage h.post c.frame.rank_size h.strict
  obtain ⟨p,q,d,_,hp⟩ := z.rerouted h.sites h.card hm' g
  let r : Route z R := ⟨h,m,j',l',e',f,renumber a P,hm',p,q,hp,d⟩
  refine ⟨r,⟨hs,hex,?_⟩,n,j,l,e,P,a,hm,ha,rfl⟩
  exact fun v => (Nat.cast_le.mpr card_image_le).trans (hw v)

theorem Moves.pick_exact (z : Moves c W) (ht : b.θ ≤ 1) (he : ExitReady c)
    (g : Scale.Growth 60000000 b.d) (hh : Frame.FilterReady.{u} b.d) :
    ∃ (R : Moves.Places c) (r : Route z R), Picked r ∧ r.Exact := by
  obtain ⟨R,hr⟩ := z.assign
  exact ⟨R,hr.pick_exact ht he g hh⟩

theorem stage_completion_exact (c : ColorsAt b i s A) (ha : Watch b.d 5 A)
    (hw : Watch b.d 5 W) (ht : b.θ ≤ 1) (he : ExitReady c)
    (g : Scale.Growth 60000000 b.d) (hh : Frame.FilterReady.{u} b.d) :
    ∃ z : Moves c W, PaymentBounds z ∧ Protect.Intervals
      (Sum.elim (Sum.elim (b.measure A) (Protect.exterior W)) (colorMeasure c.T))
      b.d 8 z.U ∧ ∃ (R : Moves.Places c) (r : Route z R), Picked r ∧ r.Circuits ∧ r.Exact := by
  obtain ⟨z,hz,hu⟩ := stage_payments c ha hw
  obtain ⟨R,r,hr,he⟩ := z.pick_exact ht he g hh
  exact ⟨z,hz,hu,R,r,hr,r.circuits g hr,he⟩

end LinearArboricity.Payment
