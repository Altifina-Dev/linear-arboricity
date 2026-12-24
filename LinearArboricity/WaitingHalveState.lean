import LinearArboricity.WaitingHalveDivide
import LinearArboricity.PaymentEndDivision
import LinearArboricity.PaymentEndHistory
import LinearArboricity.PaymentEndBounds
import LinearArboricity.PaymentEndMeasure
import LinearArboricity.CourseLimits
import LinearArboricity.PrimeHalve
import LinearArboricity.PrimeFlatFee
import LinearArboricity.PrimeFlatRecords

/-! Activated levels. The receiver and the eligible edges stay
fixed until the last split. Only the index type of groups changes. -/

open Finset SimpleGraph Real
open scoped Classical

namespace LinearArboricity.Channel
open Payment Fragments Scale Splitting Terminal Terminal.Project
  Terminal.Links Terminal.Directions Terminal.Sequence Terminal.Free.Slots

universe u

variable {V : Type u} [Fintype V] {b : Setup V} {i : b.Time} {s : Position b i.val}
    {A : Finset (Finset V)} {D : b.Tasks i} {k r n m z c : ℕ}
    {I U : Type u} [Fintype I] [Fintype U]

structure Activated (b : Setup V) (i : b.Time) (s : Position b i.val)
    (A : Finset (Finset V)) (D : b.Tasks i) (k r z : ℕ)
    (I U : Type u) [Fintype I] [Fintype U] where
  course : Course b i s A D ⌊L2 b.d^25⌋₊
  H : SimpleGraph V
  M : SimpleGraph V
  X : Finset V
  L : I → SimpleGraph V
  S : Finset (Sym2 V)
  T : Finset (I × V)
  p : I × V → I × V → Bool
  labels : Labels U b.BodyID I V
  part : U → Bool
  sample : I → Qualified b.G D b.d ((1+b.θ/2)*b.d) → Finset V
  depth : 2^r*k = b.ks.get i
  transfer : z ≤ r
  size : 2*k ≤ L2 b.d
  room : Room labels.tags D k
  book : Book D (fun j => b.tags j i) b.d (b.quota i) (b.time i) (number labels) k r
  waste : Waste D (number labels) k b.d X (Channel.toll b.d (Waiting.iota b.w/2) r)
  left : ∀ a, labels.flag a = true ↔ labels.vtx a ∈ (D (labels.col a)).A
  right : ∀ a, labels.flag a = false ↔ labels.vtx a ∈ (D (labels.col a)).B
  expenses : Turn.Expenses D (Turn.skew labels) b.d r 3 (Payment.sep b.w i.val)
  exposed : Exposure b.G s.L s.M (b.real i) s.X (b.measure A) (b.amount A)
    b.d z H M X (fun w => edgeList (L w))
  eligible : Transfer.Eligible b.G M S b.d
  present : ∀ e ∈ S, ∃ w, e ∈ (L w).edgeSet
  girth : ∀ w, Girth (L w) (blockSize b.d 1000)
  sparse : Sparse (sheets L) T (blockSize b.d 500)
  windows : ∀ w, Windows (L w) S (blockSize b.d 500) 5
  within : ∀ E : Input (I × V) U (b.BodyID × I),
    (∀ a, E.place a = assigned labels.location part a) → Within E (sheets L) T p k
  saved : Saved L labels.tags T p part sample (residual b.d k)

end LinearArboricity.Channel
