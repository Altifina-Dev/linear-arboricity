import LinearArboricity.Panel
import LinearArboricity.CoarseSplit

/-! The two ends of a tag are a copy of the ordinary vertex and
one of two hubs. The hub index records whether direction and
bipartition agree. Ordinary edges use separate bins at each end. -/

open Finset
open scoped Classical

namespace LinearArboricity.Channel
open Fragments Balance Splitting Signs

universe u

variable {V J I U C : Type u} [Fintype V] [Fintype J] [Fintype I] [Fintype U]
    [Fintype C]

structure Labels (U J I V : Type u) where
  col : U → J
  grp : U → I
  vtx : U → V
  dir : U → Bool
  side : J → V → Bool

abbrev Arc (V I U : Type u) := (I × Sym2 V) ⊕ U
abbrev Node (V J I C : Type u) := I × ((V × Bool × Option C) ⊕ (J × Bool))
abbrev Outer (V J I : Type u) := I × ((V × Bool) ⊕ (J × Bool))

def group (x : Outer V J I) := x.1

def collect (x : Node V J I C) : Outer V J I :=
  (x.1,Sum.map (fun v => (v.1,v.2.1)) id x.2)

def hub (x : Node V J I C) : Option J :=
  x.2.elim (fun _ => none) (fun h => some h.1)

def atHub (C : Type u) (j : J) (i : I) (b : Bool) : Node V J I C := (i,.inr (j,b))

def atTag (C J : Type u) (v : V) (i : I) (b : Bool) : Node V J I C := (i,.inl (v,b,none))

variable (l : Labels U J I V) (a : I → Bool → Sym2 V → V × C)

def Labels.half (z : U) := l.dir z == l.side (l.col z) (l.vtx z)

def pos (b : Bool) : Arc V I U → Node V J I C
  | .inl (i,e) => (i,.inl ((a i b e).1,b,some (a i b e).2))
  | .inr z =>
    if l.dir z = b then atTag C J (l.vtx z) (l.grp z) b
    else atHub C (l.col z) (l.grp z) (l.half z)

def port (b : Bool) := collect ∘ pos l a b

noncomputable def pile (j : J) (i : I) (v : V) : Finset (Arc V I U) :=
  (univ.filter fun z => l.col z = j ∧ l.grp z = i ∧ l.vtx z = v).image Sum.inr

noncomputable def values (A : I → Finset (Sym2 V)) (f : I → Sym2 V → ℝ) :
    Arc V I U → ℝ :=
  Sum.elim (fun p => masked (A p.1) (f p.1) p.2) (fun _ => 1/2)

omit [Fintype I] [Fintype J] [Fintype V] in
theorem in_pile {e : Arc V I U} {j : J} {i : I} {v : V} :
    e ∈ pile l j i v ↔ ∃ z, l.col z = j ∧ l.grp z = i ∧ l.vtx z = v ∧ Sum.inr z = e := by
  simp [pile,and_assoc]

omit [Fintype I] [Fintype J] [Fintype V] in
theorem distinct : Distinct (pile l) := by
  intro j i v j' i' v' e he hf
  obtain ⟨z,rfl,rfl,rfl,rfl⟩ := (in_pile _).mp he
  simpa [pile] using hf

omit [Fintype I] [Fintype J] [Fintype V] [Fintype C] [Fintype U] in
theorem pos_group (e : Arc V I U) (b : Bool) :
    group (port l a b e) = Sum.elim Prod.fst l.grp e := by
  rcases e with ⟨i,e⟩|z
  · rfl
  · simp only [port,Function.comp_apply,pos]
    split <;> rfl

omit [Fintype I] [Fintype J] [Fintype V] [Fintype C] [Fintype U] in
theorem pos_hub (z : U) :
    ends (pos l a false) (pos l a true) (.inr z) (!l.dir z) =
    atHub C (l.col z) (l.grp z) (l.half z) := by
  cases hd : l.dir z <;> simp [ends,pos,hd]

omit [Fintype I] [Fintype J] [Fintype V] [Fintype C] [Fintype U] in
theorem pos_tag (z : U) :
    ends (pos l a false) (pos l a true) (.inr z) (l.dir z) =
    atTag C J (l.vtx z) (l.grp z) (l.dir z) := by
  cases hd : l.dir z <;> simp [ends,pos,hd]

end LinearArboricity.Channel
