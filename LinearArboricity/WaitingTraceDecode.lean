import LinearArboricity.WaitingTraceSerial

/-! Reconstruction for a fixed code. -/

open Finset SimpleGraph
open scoped Classical

namespace LinearArboricity.Terminal.Trace
open LocalLemma Sequence Directions Board

variable {V F : Type*} {G : SimpleGraph V} {P Q : Sequence G}
    {B : Board G F} {D l t a b r : ℕ} {C : Serial B D} {x y z : F → Bool} {c : Bool}

structure Plan (B : Board G F) (P : Sequence G) (l t a b r : ℕ) : Prop where
  long : 2 < P.len
  closed : P.atV P.len = P.atV 0
  win : Window (B.label P) P.len l t a b
  early : r < a
  remember : b < P.len → B.label P r = B.label P b

lemma plan (hl : 0 < l) (ht : 0 < t) (hn : 2*l ≤ P.len) (hn' : 2 < P.len)
    (hc : P.atV P.len = P.atV 0)
    (hm : ∀ i, i+l ≤ P.len → 3*t < (chunk (B.label P) i l).card) :
    ∃ a b r, Plan B P l t a b r := by
  obtain ⟨a,b,hw⟩ := window ht hl hn hm
  rcases hw.old with he|he
  · exact ⟨a,b,0,hn',hc,hw,hw.positive,fun h => False.elim (h.ne he)⟩
  · obtain ⟨r,hr,h⟩ := mem_image.mp he
    exact ⟨a,b,r,hn',hc,hw,mem_range.mp hr,fun _ => h⟩

def Serial.target (C : Serial B D) (P : Sequence G) (b : ℕ) :=
  if b < P.len then C.read P b else 0

lemma decode (hg : Girth G (4*l)) (hp : Plan B P l t a b r) (hq : Plan B Q l t a b r)
    (hn : P.len = Q.len) (hf : B.label P 0 = B.label Q 0)
    (hs : C.read P 0 = C.read Q 0) (ht : C.target P b = C.target Q b)
    (hx : B.runs (mix (newSigns (B.label P) a b) x y) c P P.len)
    (hx' : B.runs (mix (newSigns (B.label Q) a b) x z) c Q Q.len) :
    ∀ i, i ≤ b → P.atV i = Q.atV i := by
  have hw := hp.win
  obtain ⟨h0,h1⟩ := C.pair (lt_trans (by decide : 0 < 2) hp.long) (lt_trans (by decide : 0 < 2) hq.long) hf hs
  have he := agreed (prior hw hx) (prior hq.win hx') hn hp.long
    (hw.order.le.trans hw.last) h0 h1
  refine segment_unique hg hw.last hq.win.last ?_ hw.positive hw.width he
  rcases hw.last.eq_or_lt with he'|he'
  · exact (congrArg P.atV he').trans (hp.closed.trans (h0.trans
      (hq.closed.symm.trans (congrArg Q.atV (he'.trans hn).symm))))
  · have hb := he'.trans_eq hn
    have hh : B.label P b = B.label Q b :=
      (hp.remember he').symm.trans ((congrArg B.sign (edge_agree he hp.early)).trans
        (hq.remember hb))
    rw [Serial.target,Serial.target,if_pos he',if_pos hb] at ht
    exact (C.pair he' hb hh ht).1

lemma recover (hp : Plan B P l t a b r) (hq : Plan B Q l t a b r)
    (hn : P.len = Q.len) (he : ∀ i, i ≤ b → P.atV i = Q.atV i)
    (hx : B.runs (mix (newSigns (B.label P) a b) x y) c P P.len)
    (hx' : B.runs (mix (newSigns (B.label Q) a b) x y) c Q Q.len) :
    ∀ i, i ≤ P.len → P.atV i = Q.atV i := by
  rw [← same_signs B he hp.win.order.le,← hn] at hx'
  exact agreed hx hx' hn hp.long le_rfl (he 0 (Nat.zero_le _))
    (he 1 (hq.win.positive.trans hq.win.order))

end LinearArboricity.Terminal.Trace
