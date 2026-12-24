import LinearArboricity.FullLineReach
import LinearArboricity.RoundEnter

/-! Forgetting orientations adds the two rows of the reservation.
Every marked incidence still has a distinct place in the undirected split. -/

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


variable {p : Board b i s A D n k r y I U}

theorem Narrow.row_card (h : Narrow σ u₀ S R p 1) (j : I) (v : V) :
    (row σ (R j) v).card ≤ 2 := by
  have hh := Nat.add_le_add (h.rows j v false) (h.rows j v true)
  rw [atRow,atRow,Balance.piece_count] at hh
  exact hh

theorem Narrow.col_card (h : Narrow σ u₀ S R p 1) (j : I) (v : Sym2 V) :
    (col σ (R j) v).card ≤ 2 := by
  have hh := Nat.add_le_add (h.cols j v false) (h.cols j v true)
  rw [atCol,atCol,Balance.piece_count] at hh
  exact hh

theorem Narrow.gaps (h : Narrow σ u₀ S R p 1) (a : Sharp p) (j : I) (v : V) :
    (row σ (R j) v).card ≤ Turn.gaps p.labels (RoundBoard.enter a).graph k j v := by
  change _ ≤ 2*k - ((portion b.H (p.T j)).degree v + (Turn.rows p.labels j v).card)
  rw [← Turn.capacity_total,Channel.sizes,← Balance.piece_count (row σ (R j) v) u₀]
  have hc := RoundBoard.degree_part (H := b.H) (p.directed j) v
  have ha := h.safe.room j v false
  have hb := h.safe.room j v true
  unfold atRow at ha hb
  omega

end LinearArboricity.Sockets.Line
