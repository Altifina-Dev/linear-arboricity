import LinearArboricity.FullExactRoute
import LinearArboricity.PaymentAssemble

/-! Running every main stage with the strict path exclusion. Preserve
the matching witness in the archive along with the ordinary list
report, so all later procedures can take the same run as input. -/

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

open Terminal.Sequence

def ExactStage (b : Setup V) (i : b.Time) (F : b.Batch i) : Prop :=
  ∃ (s : Position b i.val) (A W : Finset (Finset V)) (c : ColorsAt b i s A)
      (z : Moves c W) (R : Moves.Places c) (r : Route z R),
    PaymentBounds z ∧ Picked r ∧ r.Circuits ∧ r.Exact ∧ F = r.after

def ExactReport (b : Setup V) : Result b := fun i F Y =>
  ListReport b i F Y ∧ ExactStage b i F

theorem reassemble_exact (b : Setup V) (ht : b.θ ≤ 1) (hi : iota b.w ≤ b.θ/1000)
    (g : Scale.Growth 60000000 b.d) (hh : Frame.FilterReady.{u} b.d) :
    Reassembles b (fun _ _ _ c => ExitReady c) (ExactReport b) := by
  intro i s A c he
  refine ⟨c.saved,c.watch,fun z => ?_⟩
  obtain ⟨R,r,h,hx⟩ := z.pick_exact ht he g hh
  refine ⟨r.J,r.watched,r.joins,r.left,r.pool_watch h g,?_⟩
  intro Y _ hy
  refine ⟨?_,s,A,c.saved,c,z,R,r,z.bounds,h,r.circuits g h,hx,rfl⟩
  refine ⟨r.bank,r.tickets,r.load h.sums,h.tickets,?_⟩
  intro k v w hw
  change (r.after k).Walk v v at w
  rcases r.classify hw with ⟨p,hp,he⟩ | hp
  · exact ⟨_,_,r.ring_offer hy hp he⟩
  by_cases ha : small b (r.labels k v)
  · obtain ⟨E,hE⟩ := r.small_offer hw hp h hy ha
    exact ⟨E,_,hE⟩
  obtain ⟨E,hE⟩ := r.big_offer hw hp h hy ht hi g ha
  exact ⟨E,_,hE⟩

/-- The resulting run has the ordinary type required for the
remainder procedure. Its actual color classes at each stage come
from a matching with the manuscript exclusion. -/
theorem stages_exact {A₀ : Finset (Finset V)} (ha : Watch b.d 3 A₀)
    (h : MainSplit b) (ht : b.θ ≤ 1) (hi : iota b.w ≤ b.θ/1000)
    (g : Scale.Growth 60000000 b.d) (hh : Frame.FilterReady.{u} b.d) :
    ∃ f : Run b (ListReport b) A₀, ∀ i, ExactStage b i (f.last.F i) := by
  obtain ⟨f⟩ := run h (reassemble_exact b ht hi g hh) ha
  have ha : Archive (ListReport b) A₀ f.last f.A :=
    ⟨f.guard.size,f.guard.overlap,f.guard.base,f.guard.fixed,
      fun i hi Y hs hy => (f.guard.reports i hi Y hs hy).1⟩
  have h0 : Loss f.last.X f.last.X f.A (iota b.w / 2) := by
    intro Z _
    have hp := b.scales.iota_pos
    simp
    positivity
  exact ⟨⟨f.last,f.A,ha,f.slack⟩,fun i => (f.reports (Subset.refl _) h0 i).2⟩

/-- One degree cutoff suffices for the two formulations. -/
theorem Frame.eventually_both :
    ∃ D : ℕ, ∀ d ≥ D, Frame.Adequate.{u} d ∧ Frame.FilterReady.{u} d := by
  obtain ⟨D,hD⟩ := Frame.eventually_adequate.{u}
  obtain ⟨D',hD'⟩ := Frame.eventually_filter_ready.{u}
  exact ⟨max D D',fun d hd => ⟨hD d (max_le_iff.mp hd).1,hD' d (max_le_iff.mp hd).2⟩⟩

end LinearArboricity.Payment
