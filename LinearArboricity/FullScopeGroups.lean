import LinearArboricity.FullBindNext
import LinearArboricity.FullBindGaps
import LinearArboricity.FullScopeDivide
import LinearArboricity.FullLineStart

/-! The first scheduled split separates each class. Later splits need
only retain the assignments and respect their degree contribution. -/

open Finset SimpleGraph Real
open scoped Classical

namespace LinearArboricity.Sockets.Line
open Channel
open Payment Fragments Scale Splitting Transfer Potential

universe u

variable {V : Type u} [Fintype V] {b : Setup V} {i : b.Time} {s : Position b i.val}
    {A : Finset (Finset V)} {D : b.Tasks i} {k r n y : ℕ}
    {I U : Type u} [Fintype I] [Fintype U]

variable {σ : Spec V} {u₀ : Dir V} {S : Bag V} {R : I → Bag V} {δ : ℝ}

open Separation


open RoundBoard


set_option maxHeartbeats 1000000 in
theorem at_cost {c : ℕ} (h : Course b i s A D ⌊L2 b.d^25⌋₊)
    (params : Endgame.Parameters b)
    {p : Board b i s A D ⌊L2 b.d^25⌋₊ c r y I U}
    (sock : Narrow σ u₀ S R p 1) (clear : ∀ e ∈ S, e ∉ b.G.edgeSet)
    (a : Sharp p) {F : I → SimpleGraph V} (hm : Middle p F 1)
    (hc : c = Payment.sep b.w i.val) (he : 2^r*c = b.ks.get i) (hy : y ≤ r)
    (hs : Payment.sep b.w i.val = 2*(2*(2*k))) :
    Divided b i s A D σ S := by
  have hh : c = 2*(2*(2*k)) := hc.trans hs
  clear hc
  subst c
  obtain ⟨f,hf⟩ := RoundBoard.start a hm hs.symm (hs ▸ large_sep b i)
  have hc' (j l : I) (e : Sym2 V) (he : e ∈ R j) :
      e ∉ ((RoundBoard.enter a).graph l).edgeSet :=
    fun hu => clear _ (sock.distribution.sub j he)
      (edgeSet_mono ((RoundBoard.enter a).sub l) hu)
  obtain ⟨q,Y,hq,α,hα,hfit⟩ := hf.tied_advance h rfl he (by simpa using hs)
    (by decide) hc' sock.row_card sock.col_card (sock.gaps a)
  exact hq.divide h params (again he) hs (by omega)
    (sock.distribution.map (Y := fun j => Balance.piece (R j) (α j))
      (fun j => distribute _ _))
    (fun j => hα j.1 j.2) (fun j v => hfit j.1 v j.2)

/-- Proposition 9.2, division of a main group. The first two parts
for all coarse groups are supplied at the initial division. -/
theorem groups (params : Endgame.Parameters b) (s : Position b i.val) (ha : Watch b.d 5 A)
    (hδ : δ * Payment.sep b.w i.val ≤ 1/2)
    (hready : Sockets.Ready σ u₀ b.o δ (b.ks.get i) (b.E i) S)
    (hclear : ∀ e ∈ S, e ∉ b.G.edgeSet) :
    ∃ D : b.Tasks i, Divided b i s A D σ S := by
  have hh : Disjoint (b.E i) S := by
    refine disjoint_left.mpr ?_
    intro e he hf
    exact hclear e hf (edgeSet_mono (show First.full b ≤ b.G from sdiff_le)
      (mem_list.mp ((First.branch b i).1 he)))
  obtain ⟨D,c⟩ := first_course (i := i) s ha
    (Nat.floor_le (pow_nonneg b.large.regular.pos.le 25)) params.walk
  obtain ⟨I,U,_,_,p,w,R,hp,h,a⟩ := Line.enter c hready hh
  obtain ⟨r,y,J,_,q,F,T,hs,hq,hm,he,hy⟩ := hp.reach c hδ a h
  obtain ⟨l,hl⟩ := RoundBoard.levels b i
  exact ⟨D,at_cost c params hs hclear hq hm rfl he hy hl⟩

end LinearArboricity.Sockets.Line
