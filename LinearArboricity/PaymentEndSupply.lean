import LinearArboricity.PaymentEndOpening
import LinearArboricity.WaitingScoreDivide

/-! Interface from the cost-two groups to the terminal splits.
The exposure and the tag books still refer to the current receiver.
The final two rounds will monitor both the stage measures and the
normalized tag densities on all these groups. -/

open Finset SimpleGraph Real
open scoped Classical

namespace LinearArboricity.Payment.Endgame

open Scale Body Waiting Splitting Fragments Terminal Terminal.Project
  Terminal.Links Terminal.Trace Terminal.Directions Terminal.Sequence Terminal.Free.Slots

universe u

variable {V : Type u} [Fintype V] {b : Setup V} {i : b.Time} {s : Position b i.val}
    {A : Finset (Finset V)} {D : b.Tasks i} {k r n m : ℕ}
    {W I U : Type u} [Fintype W] [Fintype I] [Fintype U]

def power := Transfer.r0 * 12 + 6

def multiplicity {J : Type u} (tags : J → W → V → Finset I)
    (j : J) (w : W) (v : V) := (tags j w v).card

structure Supply (b : Setup V) (i : b.Time) (s : Position b i.val) (A : Finset (Finset V))
    (D : b.Tasks i) (n : ℕ) (W I U : Type u) [Fintype W] [Fintype I] [Fintype U] where
  course : Channel.Course b i s A D n
  H : SimpleGraph V
  M : SimpleGraph V
  X : Finset V
  L : W → SimpleGraph V
  S : Finset (Sym2 V)
  T : Finset (W × V)
  p : W × V → W × V → Bool
  tags : b.BodyID → W → V → Finset I
  place : I → (W × V) × Bool
  f : I → Bool
  sample : U → Finset ↥T
  blocks : U → ↥T → Finset I
  family : U → Finset b.BodyID
  r : ℕ
  m : ℕ
  α : ℝ
  steps : ((r+1:ℕ):ℝ) ≤ L2 b.d^2
  rounds : ((m+2:ℕ):ℝ) ≤ 10*b.C*log b.d
  room : Room tags D 2
  distinct : Distinct tags
  position : ∀ j w v a, a ∈ tags j w v → (place a).1 = (w,v)
  history : Project.History D tags f b.d (Payment.sep b.w i.val) b.C
  book : Book D (fun j => b.tags j i) b.d (b.quota i) (b.time i) (multiplicity tags) 2 r
  waste : Waste D (multiplicity tags) 2 b.d X α
  margin : α + 18/log b.d^3 ≤ iota b.w
  exposed : Channel.Exposure b.G s.L s.M (b.real i) s.X (b.measure A) (b.amount A)
    b.d m H M X (fun w => edgeList (L w))
  eligible : Transfer.Eligible b.G M S b.d
  present : ∀ e ∈ S, ∃ w, e ∈ (L w).edgeSet
  girth : ∀ w, Girth (L w) (blockSize b.d 1000)
  sparse : Sparse (sheets L) T (blockSize b.d 500)
  windows : ∀ w, Windows (L w) S (blockSize b.d 500) 5
  fits : (prepare tags (isLarge D b.d) place f).FitsIn (sheets L) T p
  samples : Samples (prepare tags (isLarge D b.d) place f) tags sample blocks family b.d
  reserved : Reserved L tags sample blocks p (qualify b.G D b.d ((1+b.θ/2)*b.d)) b.d

def Prepared (b : Setup V) :=
  ∀ (i : b.Time) (s : Position b i.val) (A : Finset (Finset V)), Watch b.d 5 A →
    ∃ (D : b.Tasks i) (n : ℕ) (W I U : Type u) (_ : Fintype W) (_ : Fintype I) (_ : Fintype U),
      Nonempty (Supply b i s A D n W I U)

end LinearArboricity.Payment.Endgame
