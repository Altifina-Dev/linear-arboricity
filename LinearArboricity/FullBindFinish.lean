import LinearArboricity.FullBindNext
import LinearArboricity.FullBindGaps
import LinearArboricity.FullLast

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

variable [Nonempty V]

set_option maxHeartbeats 1000000 in
theorem finish {c : ℕ} (h : Course b i s A D ⌊L2 b.d^25⌋₊)
    (params : Endgame.Parameters b) (ht : b.θ ≤ 1) (hd : Transfer.Large Endgame.power b.d)
    {p : Board b i s A D ⌊L2 b.d^25⌋₊ c r y I U}
    (sock : Narrow σ u₀ S R p 1) (clear : ∀ e ∈ S, e ∉ b.G.edgeSet)
    (a : Sharp p) {F : I → SimpleGraph V} (hm : Middle p F 1)
    (hc : c = Payment.sep b.w i.val) (he : 2^r*c = b.ks.get i) (hy : y ≤ r)
    (hs : Payment.sep b.w i.val = 2*(2*(2*k))) :
    ∃ z : ColorsAt b i s A, ExitReady z ∧ Placed σ S z := by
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
  exact hq.last h params ht hd (again he) hs (by omega)
    (sock.distribution.map (Y := fun j => Balance.piece (R j) (α j))
      (fun j => distribute _ _))
    (fun j => hα j.1 j.2) (fun j v => hfit j.1 v j.2)

end LinearArboricity.Sockets.Line
