import LinearArboricity.Exposure
import LinearArboricity.ChannelAdvance
import LinearArboricity.Stable
import LinearArboricity.PaymentSubjects
import LinearArboricity.PaymentDivision

/-! A stage, its current real edges and labels, and its initial
part down to the cycle threshold. -/

open Finset SimpleGraph Real
open scoped Classical

namespace LinearArboricity.Channel
open Payment Fragments Scale Splitting Transfer Potential

universe u

variable {V : Type u} [Fintype V] {b : Setup V} {i : b.Time} {s : Position b i.val}
    {A : Finset (Finset V)} {D : b.Tasks i} {k r n y : ℕ}
    {I U : Type u} [Fintype I] [Fintype U]

structure Course (b : Setup V) (i : b.Time) (s : Position b i.val)
    (A : Finset (Finset V)) (D : b.Tasks i) (n : ℕ) : Prop where
  watch : Watch b.d 5 A
  matches_task : Matches (i := i) b.P b.Q s.D D
  source : Source D (fun j => b.tags j i) b.d
  range : (n:ℝ) ≤ L2 b.d^25
  walk : LargeWalk b.d
  transfer : Transfer.Large 7 b.d

structure Board (b : Setup V) (i : b.Time) (s : Position b i.val)
    (A : Finset (Finset V)) (D : b.Tasks i) (n k r z : ℕ)
    (I U : Type u) [Fintype I] [Fintype U] where
  L : SimpleGraph V
  N : SimpleGraph V
  X : Finset V
  T : I → Finset (Sym2 V)
  o : I → V → V → Bool
  labels : Labels U b.BodyID I V
  exposed : Exposure b.G s.L s.M (b.real i) s.X (b.measure A) (b.amount A)
    b.d z L N X T
  data : Data D (fun j => b.tags j i) b.d n (b.quota i) (b.time i) labels k r X
    (Waiting.iota b.w) T o
  directed : ∀ j, DirectedSet (T j) (o j)
  real : ∀ j, T j ⊆ edgeList b.H
  left : ∀ z, labels.side (labels.col z) (labels.vtx z) = true ↔
    labels.vtx z ∈ (D (labels.col z)).A
  right : ∀ z, labels.side (labels.col z) (labels.vtx z) = false ↔
    labels.vtx z ∈ (D (labels.col z)).B

def High (p : Board b i s A D n k r r I U) : Prop :=
  ∀ j, Stable b.G b.H (b.G \ (b.L₀ ⊔ b.M₀)) p.N b.S p.X b.d k (i.val+1+r)
    (Splitting.target b.d) (4*Waiting.iota b.w) (Waiting.iota b.w / Payment.sep b.w i.val)
    b.a b.rank (p.o j) (p.T j)

theorem less_transfer (h : Transfer.Large 8 b.d) : Transfer.Large 7 b.d := by
  refine ⟨h.cover,h.growth.degree,h.growth.log_degree,?_,?_⟩
  · have hh := h.growth.log_log
    push_cast at hh ⊢
    linarith
  · exact (pow_le_pow_right₀ (one_le_two.trans (h.growth.one 4))
      (show 2*(7+r0) ≤ 2*(8+r0) by omega)).trans h.growth.last

end LinearArboricity.Channel
