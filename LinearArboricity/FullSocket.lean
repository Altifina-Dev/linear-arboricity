import LinearArboricity.NestedSplit

/-! Detaching an edge leaves a position at its designated end. We keep
the old edge as the name of that position. A class can likewise be
named by one of its members. -/

open Finset SimpleGraph
open scoped Classical

namespace LinearArboricity.Sockets
open Balance

universe u v

structure Spec (V : Type u) where
  site : Sym2 V → V
  cls : Sym2 V → Sym2 V

variable {V : Type u} {I : Type v}

abbrev Bag (V : Type u) := Finset (Sym2 V)
abbrev Dir (V : Type u) := Sym2 V → Bool

noncomputable def row (s : Spec V) (S : Bag V) (v : V) :=
  S.filter (fun e => s.site e = v)

noncomputable def col (s : Spec V) (S : Bag V) (c : Sym2 V) :=
  S.filter (fun e => s.cls e = c)

noncomputable def atRow (s : Spec V) (S : Bag V) (o : Dir V) (v : V) (i : Bool) :=
  piece (row s S v) o i

noncomputable def atCol (s : Spec V) (S : Bag V) (o : Dir V) (c : Sym2 V) (i : Bool) :=
  piece (col s S c) o i

structure Small (s : Spec V) (S : Bag V) (a : ℝ) : Prop where
  site : ∀ v, ((row s S v).card : ℝ) ≤ a
  cls : ∀ c, ((col s S c).card : ℝ) ≤ a

def Separate (s : Spec V) (S : Bag V) := ∀ c, (col s S c).card ≤ 1

structure Distribution (S : Bag V) (R : I → Bag V) : Prop where
  sub : ∀ i, R i ⊆ S
  once : ∀ e ∈ S, ∃! i, e ∈ R i

structure Painted [Fintype V] (s : Spec V) (S : Bag V)
    (F : I → SimpleGraph V) (R : I → Bag V) : Prop extends Distribution S R where
  separate : ∀ i, Separate s (R i)
  space : ∀ i v, (F i).degree v + (row s (R i) v).card ≤ 2

structure Evenly (s : Spec V) (S : Bag V) (o : Dir V) (α : ℝ) (b : Dir V) : Prop where
  site : ∀ v i, Fair (atRow s S o v i) (fun _ => α) b
  cls : ∀ c i, Fair (atCol s S o c i) (fun _ => α) b

end LinearArboricity.Sockets
