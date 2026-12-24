import LinearArboricity.PaymentEndReserve
import LinearArboricity.PaymentEndLabels
import LinearArboricity.PrimeVarianceEscape
import LinearArboricity.RoundEnter

/-! The first choice of parts, using the escape bound obtained
from the actual family tests at this level. -/

open Finset SimpleGraph Real
open scoped Classical

namespace LinearArboricity.Channel.RoundBoard

open Payment Fragments Scale Splitting Terminal Terminal.Project
  Terminal.Links Terminal.Directions Terminal.Sequence

universe u

variable {V : Type u} [Fintype V] {b : Setup V} {i : b.Time} {s : Position b i.val}
    {A : Finset (Finset V)} {D : b.Tasks i} {k r n m z : ℕ}
    {I U : Type u} [Fintype I] [Fintype U]

variable (p : RoundBoard b i s A D ⌊L2 b.d^25⌋₊ k r z m I U)
    (params : Endgame.Parameters b) (course : Course b i s A D ⌊L2 b.d^25⌋₊)
    (hr : 2^r*k = b.ks.get i) (hl : log b.w/2 ≤ k)
include params course hr hl

theorem escape (j : I) (B : Finset b.BodyID)
    (hb : qualify b.G D b.d ((1+b.θ/2)*b.d) B) :
    Escape D p.labels.tags b.d k (Body.eta b.ρ b.θ) j B := by
  have hh : Payment.small b B := by
    have hu := hb.2.1
    simp only [course.matches_task.body] at hu
    exact hu
  have hc (v : V) : ∑ l ∈ B, number p.labels l j v ≤ 2*k := by
    refine le_trans (sum_le_sum_of_subset (f := fun l => number p.labels l j v)
      (subset_univ B)) ?_
    unfold number
    rw [Turn.capacity_total]
    exact (Nat.le_add_left _ _).trans (p.capacity j v)
  have he := group_escape course.matches_task p.tests.book p.tests.families hr hl
    params.one params.escape j hh hc
  rw [← p.labels.counts] at he
  exact he

theorem reserve (hu : (k:ℝ) ≤ 2*log b.w)
    (hg : ∀ j, Girth (p.graph j) (blockSize b.d 1000)) :
    ∃ (T : Finset (I × V)) (f : I × V → I × V → Bool) (part : U → Bool)
      (R : I → Qualified b.G D b.d ((1+b.θ/2)*b.d) → Finset V),
      Saved p.graph p.labels.tags T f part R (margin b.d k) ∧
      Free.Slots.Sparse (sheets p.graph) T (Payment.window b.d) ∧
      ∀ L : Input (I × V) U (b.BodyID × I), (∀ e, L.place e = (p.labels.location e,part e)) →
        Within L (sheets p.graph) T f k := by
  have hs := s.subjects course.matches_task
  have hc := params.reserve hl hu
  have hk : 0 < k := by have := hc.lower; omega
  have hd : Fintype.card I ≤ b.d := by
    rw [p.cardinal hr hk]
    exact (Nat.le_mul_of_pos_right _ hk).trans (hr.le.trans hs.stage)
  have hw : (1+b.θ/2)*b.d ≤ 2*b.d := mul_le_mul_of_nonneg_right
    (by linarith only [params.one]) (Nat.cast_nonneg _)
  exact Terminal.Project.reserve hs params.transfer le_rfl (fun v => b.degree v)
    hd (p.labels.room p.capacity p.tests.book) p.labels.distinct hw hg hc
    (p.escape params course hr hl) p.labels.position (p.labels.space p.capacity)

end LinearArboricity.Channel.RoundBoard
