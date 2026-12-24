import LinearArboricity.TurnRecord
import LinearArboricity.TurnExpenses
import LinearArboricity.TurnMass
import LinearArboricity.TurnTransfer
import LinearArboricity.PrimeVarianceComponent
import LinearArboricity.MainSplits

/-! During the three prescribed rounds the directions of the
darts serve only to enforce agreement at real midpoints. -/

open Finset SimpleGraph Real
open scoped Classical

namespace LinearArboricity.Channel
open Payment Fragments Scale Splitting Transfer Potential

universe u

variable {V : Type u} [Fintype V] {b : Setup V} {i : b.Time} {s : Position b i.val}
    {A : Finset (Finset V)} {D : b.Tasks i} {k r n y : ℕ}
    {I U : Type u} [Fintype I] [Fintype U]

open Separation

variable {m z : ℕ} {Z : Finset V}

structure RoundBoard (b : Setup V) (i : b.Time) (s : Position b i.val)
    (A : Finset (Finset V)) (D : b.Tasks i) (n k r z m : ℕ)
    (I U : Type u) [Fintype I] [Fintype U] where
  L : SimpleGraph V
  N : SimpleGraph V
  X : Finset V
  T : I → Finset (Sym2 V)
  o : I → V → V → Bool
  labels : Labels U b.BodyID I V
  exposed : Exposure b.G s.L s.M (b.real i) s.X (b.measure A) (b.amount A)
    b.d z L N X T
  capacity : Turn.Capacity labels (fun u => portion b.H (T u)) k
  expenses : Turn.Expenses D (Turn.skew labels) b.d r m (Payment.sep b.w i.val)
  tests : Record D (fun j => b.tags j i) b.d n (b.quota i) (b.time i) labels k r X
    (Channel.toll b.d (Waiting.iota b.w/2) r)
  directed : ∀ j, DirectedSet (T j) (o j)
  real : ∀ j, T j ⊆ edgeList b.H
  left : ∀ z, labels.side (labels.col z) (labels.vtx z) = true ↔
    labels.vtx z ∈ (D (labels.col z)).A
  right : ∀ z, labels.side (labels.col z) (labels.vtx z) = false ↔
    labels.vtx z ∈ (D (labels.col z)).B

namespace RoundBoard

variable (p : RoundBoard b i s A D n k r z m I U)
def graph (j : I) := portion b.H (p.T j)

theorem edges (j : I) : edgeList (p.graph j) = p.T j := by
  ext e
  induction e using Sym2.inductionOn with
  | _ x y =>
    rw [mem_list,mem_edgeSet]
    exact ⟨fun h => h.2, fun h => ⟨mem_list.mp (p.real j h),h⟩⟩

theorem asks {R : I → V → Finset V} (h : ∀ j, Request (p.graph j) (R j) k) :
    Turn.Suitable p.labels p.graph R p.o k := by
  refine ⟨p.capacity,h,fun j x y hxy => ?_⟩
  rw [p.directed j x y hxy.2,Bool.not_not]

def Clean :=
  ∃ (F : I → SimpleGraph V) (Z Y : Finset V), p.X = Z ∪ Y ∧ Recent b.G Y 3 ∧
    ∀ j, Separated (p.graph j) (F j) b.S Z b.rank (Potential.girth b.d)

end RoundBoard

end LinearArboricity.Channel
