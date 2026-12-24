import LinearArboricity.PaymentBig

/-! Composition of the unprimed stages. The split hypothesis now
supplies only the color graphs, tag tests, exposure, and terminal
exit counts, with all subsequent choices made by the construction. -/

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

def MainSplit (b : Setup V) := Divides b (fun _ _ _ c => ExitReady c)

theorem reassemble (b : Setup V) (ht : b.θ ≤ 1) (hi : iota b.w ≤ b.θ/1000)
    (g : Scale.Growth 60000000 b.d) (hh : Frame.Adequate.{u} b.d) :
    Reassembles b (fun _ _ _ c => ExitReady c) (ListReport b) := by
  intro i s A c he
  refine ⟨c.saved,c.watch,fun z => ?_⟩
  obtain ⟨R,r,h⟩ := z.pick ht he g hh
  refine ⟨r.J,r.watched,r.joins,r.left,r.pool_watch h g,?_⟩
  intro Y _ hy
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

theorem stages (h : MainSplit b) (ht : b.θ ≤ 1) (hi : iota b.w ≤ b.θ/1000)
    (g : Scale.Growth 60000000 b.d) (hh : Frame.Adequate.{u} b.d) :
    Nonempty (Run b (ListReport b) ∅) :=
  run h (reassemble b ht hi g hh) ⟨by simp,by simp⟩

end LinearArboricity.Payment
