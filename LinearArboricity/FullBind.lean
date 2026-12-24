import LinearArboricity.FullWireSpec

/-! No real edge meets a midpoint reserved for a socket pair. -/

open Finset SimpleGraph
open scoped Classical

namespace LinearArboricity.Sockets.Bind
open Signs Fragments Separation Splitting
open Channel Channel.Turn

universe u

variable {V J I U : Type u} [Fintype V] [Fintype J] [Fintype I] [Fintype U]
    {l : Labels U J I V} {H : I → SimpleGraph V} {R : I → V → Finset V}
    {o : I → V → V → Bool} {k : ℕ}

variable {g : Wiring I V k} {S : Finset (Dart I V U J k)}
    {i : I} {x y : V} {j : J} {X : Finset V} {e : Sym2 V}

def landing (i : I) (a : Option (Sym2 V)) : Point I V J :=
  a.elim (idle i) (center i)

noncomputable def tether (g : Wiring I V k) (l : Labels U J I V)
    (R : I → V → Finset V) : Ends (Dart I V U J k) (Point I V J)
  | .inl z,b =>
    if b then port (l.grp z) (l.col z) else base (l.grp z) (l.vtx z) false
  | .inr (.inl (i,x,y)),b =>
    if b then center i s(x,y) else base i x (decide (y ∈ R i x))
  | .inr (.inr (.inl (i,x,t))),b => if b then landing i (g i x t) else base i x false
  | .inr (.inr (.inr (i,j))),b => if b then port i j else idle i

omit [Fintype I] [Fintype J] [Fintype V] [Fintype U] in
theorem same_group (a : Dart I V U J k) :
    (tether g l R a false).1 = (tether g l R a true).1 := by
  rcases a with z|⟨j,x,y⟩|⟨j,x,t⟩|⟨j,d⟩
  · rfl
  · rfl
  · cases h : g j x t <;> simp [tether,h,base,landing,idle,center]
  · rfl

omit [Fintype I] [Fintype J] [Fintype V] [Fintype U] in
theorem left (a : Dart I V U J k) : tether g l R a false = Turn.ends l R k a false := by
  rcases a with z|⟨j,x,y⟩|⟨j,x,t⟩|⟨j,d⟩ <;> rfl

theorem left_at (g : Wiring I V k) (v : Point I V J) :
    atEnd (tether g l R) (wires l H k) v false =
      atEnd (Turn.ends l R k) (wires l H k) v false := by
  ext a
  simp only [atEnd,mem_filter,left]

theorem unchanged (g : Wiring I V k) (v : Point I V J)
    (hi : ∀ i, v ≠ idle i) (hc : ∀ i e, v ≠ center i e) :
    atEnd (tether g l R) (wires l H k) v true =
      atEnd (Turn.ends l R k) (wires l H k) v true := by
  ext a
  rcases a with z|⟨j,x,y⟩|⟨j,x,t⟩|⟨j,d⟩
  · simp [atEnd,Turn.ends,tether]
  · simp [atEnd,Turn.ends,tether]
  · cases h : g j x t <;>
      simp [atEnd,Turn.ends,tether,h,landing,Ne.symm (hi j),fun e => Ne.symm (hc j e)]
  · simp [atEnd,Turn.ends,tether]

theorem center_at (i : I) (e : Sym2 V) :
    atEnd (tether g l R) (wires l H k) (center i e) true =
      atEnd (Turn.ends l R k) (wires l H k) (center i e) true ∪ tied g l H i e := by
  ext a
  rcases a with z|⟨j,x,y⟩|⟨j,x,t⟩|⟨j,d⟩
  · simp [atEnd,Turn.ends,tether,tied,vacancy]
  · simp [atEnd,Turn.ends,tether,tied,vacancy]
  · by_cases hj : j = i
    · subst j
      cases h : g i x t <;>
        simp [atEnd,Turn.ends,tether,tied,vacancy,h,landing,idle,center,mem_wires,valid]
    · cases h : g j x t <;>
        simp [atEnd,Turn.ends,tether,tied,vacancy,h,landing,idle,center,hj,Ne.symm hj]
  · simp [atEnd,Turn.ends,tether,tied,vacancy]

end LinearArboricity.Sockets.Bind
