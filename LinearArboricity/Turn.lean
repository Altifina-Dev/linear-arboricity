import LinearArboricity.PrimeRequest
import LinearArboricity.ChannelTrace

/-! The incidence graph for a prescribed round. Subdivide every
real edge. Its midpoint enforces agreement of the two ends until
the edge is transferred. A prescribed pair gets a separate vertex.
Vacancies and parity corrections use one free vertex per group. -/

open Finset SimpleGraph
open scoped Classical

namespace LinearArboricity.Channel.Turn
open Signs Fragments Separation Splitting

universe u

variable {V J I U : Type u} [Fintype V] [Fintype J] [Fintype I] [Fintype U]
    {l : Labels U J I V} {H : I → SimpleGraph V} {R : I → V → Finset V}
    {o : I → V → V → Bool} {k : ℕ}

abbrev Dart (I V U J : Type u) (k : ℕ) :=
  U ⊕ (I × V × V) ⊕ (I × V × Fin (2*k)) ⊕ I × J
abbrev Point (I V J : Type u) := I × Option ((V × Bool) ⊕ Sym2 V ⊕ J)

variable (l H R o k)

def base (i : I) (x : V) (b : Bool) : Point I V J := (i,some (.inl (x,b)))
def center (i : I) (e : Sym2 V) : Point I V J := (i,some (.inr (.inl e)))
def port (i : I) (j : J) : Point I V J := (i,some (.inr (.inr j)))
def idle (i : I) : Point I V J := (i,none)

def flagHub : Point I V J → Option (Option J)
  | (_,none) => some none
  | (_,some (.inr (.inr j))) => some (some j)
  | _ => none

def actual (i : I) (x y : V) : Dart I V U J k := .inr (.inl (i,x,y))
def vacancy (i : I) (x : V) (t : Fin (2*k)) : Dart I V U J k := .inr (.inr (.inl (i,x,t)))
def extra (i : I) (j : J) : Dart I V U J k := .inr (.inr (.inr (i,j)))

noncomputable def ends : Ends (Dart I V U J k) (Point I V J)
  | .inl z,b =>
    if b then port (l.grp z) (l.col z) else base (l.grp z) (l.vtx z) false
  | .inr (.inl (i,x,y)),b =>
    if b then center i s(x,y) else base i x (decide (y ∈ R i x))
  | .inr (.inr (.inl (i,x,_))),b => if b then idle i else base i x false
  | .inr (.inr (.inr (i,j))),b => if b then port i j else idle i

def coeff : Ends (Dart I V U J k) Bool
  | .inl z,b => if b then l.side (l.col z) (l.vtx z) else true
  | .inr (.inl (i,x,y)),b => if b then o i x y else true
  | _,_ => true

noncomputable def rows (i : I) (x : V) := univ.filter (fun z => l.grp z = i ∧ l.vtx z = x)
noncomputable def cols (i : I) (j : J) := univ.filter (fun z => l.grp z = i ∧ l.col z = j)
noncomputable def gaps (i : I) (x : V) := 2*k - ((H i).degree x + (rows l i x).card)

noncomputable def valid : Dart I V U J k → Prop
  | .inl _ => True
  | .inr (.inl (i,x,y)) => (H i).Adj x y
  | .inr (.inr (.inl (i,x,t))) => t.val < gaps l H k i x
  | .inr (.inr (.inr (i,j))) => (cols l i j).card % 2 = 1

noncomputable def wires := univ.filter (valid l H k)

omit [Fintype V] [Fintype J] [Fintype I] [Fintype U] in
theorem ends_group (e : Dart I V U J k) :
    (ends l R k e false).1 = (ends l R k e true).1 := by
  rcases e with z|⟨i,x,y⟩|⟨i,x,t⟩|⟨i,j⟩ <;> rfl

variable {l H R o k}

theorem mem_wires {e : Dart I V U J k} : e ∈ wires l H k ↔ valid l H k e := by
  simp [wires]

structure Suitable (l : Labels U J I V) (H : I → SimpleGraph V)
    (R : I → V → Finset V) (o : I → V → V → Bool) (k : ℕ) : Prop where
  room : ∀ i x, (H i).degree x + (rows l i x).card ≤ 2*k
  asks : ∀ i, Request (H i) (R i) k
  oriented : ∀ i x y, (H i).Adj x y → o i x y = !o i y x

end LinearArboricity.Channel.Turn
