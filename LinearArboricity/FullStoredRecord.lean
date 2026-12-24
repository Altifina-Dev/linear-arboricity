import LinearArboricity.FullSaved
import LinearArboricity.FullStoredDivision

/-! A record of a whole batch. The refinement, payment intervals,
filtered matching, and joins refer to the same colors. Its stored
sets contain every window of each real color. -/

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

open Channel Sockets

abbrev Rule (b : Setup V) :=
  ∀ {i : b.Time} {s : Position b i.val} {A : Finset (Finset V)}
    (c : ColorsAt b i s A), Moves c c.saved → Prop

def CanPay {b : Setup V} (P : Rule b) :=
  ∀ {i : b.Time} {s : Position b i.val} {A : Finset (Finset V)}
    (c : ColorsAt b i s A), Watch b.d 5 A → ∃ z : Moves c c.saved, P c z

def BatchRecord {b : Setup V} (P : Rule b) (σ : Spec V) (S : Bag V)
    (i : b.Time) (F : b.Batch i) (B : Finset (Finset V)) :=
  ∃ (s : Position b i.val) (A : Finset (Finset V)) (c : ColorsAt b i s A)
      (z : Moves c c.saved) (R : Moves.Places c) (r : Route z R),
    Refinement σ S c ∧ P c z ∧ PaymentBounds z ∧ Picked r ∧ r.Circuits ∧
    r.Exact ∧ F = r.after ∧ r.fullWatch ⊆ B

variable {P : Rule b} {σ : Spec V} {S : Bag V} {F : b.Batch i}

lemma BatchRecord.enlarge (h : BatchRecord P σ S i F A) (ha : A ⊆ W) :
    BatchRecord P σ S i F W := by
  obtain ⟨s',A',c',z',R',r,h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩ := h
  exact ⟨s',A',c',z',R',r,h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈.trans ha⟩

lemma BatchRecord.paint (h : BatchRecord P σ S i F A) :
    ∃ B, Painted σ S F B := by
  obtain ⟨s',A',c',z',R',r,h₁,_,_,_,_,_,rfl,_⟩ := h
  exact h₁.placed.painted r.joins

lemma Route.record_report {z : Moves c c.saved} {R : Moves.Places c} (r : Route z R)
    (ht : b.θ ≤ 1) (hi : iota b.w ≤ b.θ/1000)
    (g : Scale.Growth 60000000 b.d) (h : Picked r) :
    Report (ListReport b) i (filled c.F r.J) z.X r.fullWatch := by
  refine ⟨r.watch_every h g,?_⟩
  intro Y _ hY
  have hy : Loss z.X Y r.watched (iota b.w) := hY.relax subset_union_left le_rfl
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

end LinearArboricity.Payment
