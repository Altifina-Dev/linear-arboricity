import LinearArboricity.WaitingExclude

/-! Edges and subintervals of sequences. -/

open Finset SimpleGraph
open scoped Classical

namespace LinearArboricity.Terminal.Sequence

variable {V A : Type*} {G : SimpleGraph V} {P Q : Sequence G}
    {π : Continuation V A} {x : V → A} {i j : ℕ} {u v w : V} {b : Bool}

def edge (P : Sequence G) (i : ℕ) := s(P.atV i,P.atV (i+1))

def hit (P : Sequence G) (e : Sym2 V) := ∃ i, i < P.len ∧ P.edge i = e

def contains (P : Sequence G) (v : V) := ∃ i, i ≤ P.len ∧ P.atV i = v

lemma incident (he : P.hit s(v,w)) : P.contains v ∧ P.contains w := by
  obtain ⟨i,hi,h⟩ := he
  rcases Sym2.eq_iff.mp h with ⟨h1,h2⟩|⟨h1,h2⟩
  · exact ⟨⟨i,hi.le,h1⟩,⟨i+1,hi,h2⟩⟩
  · exact ⟨⟨i+1,hi,h2⟩,⟨i,hi.le,h1⟩⟩

lemma follows (P : Sequence G) (b : Bool) (hi : i < P.len) :
    P.hit s(P.turn b i, P.turn b (i+1)) := by
  cases b
  · exact ⟨i,hi,rfl⟩
  · refine ⟨P.len-(i+1),by omega,?_⟩
    simp only [edge,turn,if_true,show P.len-(i+1)+1=P.len-i by omega]
    exact Sym2.eq_swap

def segment (P : Sequence G) (i j : ℕ) (h : j ≤ P.len) : Sequence G where
  len := j-i
  atV := fun a => P.atV (i+a)
  adj := fun a ha => P.adj (i+a) (by omega)
  simple := by
    intro a c ha ha' hc he
    have hh := P.simple (i+a) (i+c) (by omega) (by omega) (by omega) he
    omega

lemma segment_pass (h : P.passage π x) (h' : j ≤ P.len) :
    (P.segment i j h').passage π x := by
  intro a ha ha'
  change a < j-i at ha'
  have hp := h (i+a) (by omega) (by omega)
  change π.link (P.atV (i+a)) (x (P.atV (i+a))) (P.atV (i+(a-1))) (P.atV (i+(a+1)))
  rw [show i+(a-1)=i+a-1 by omega,show i+(a+1)=i+a+1 by omega]
  exact hp

lemma oriented (hv : P.contains v) (hw : P.contains w) (hne : v ≠ w) :
    ∃ b i j, i < j ∧ j ≤ P.len ∧ P.turn b i = v ∧ P.turn b j = w := by
  obtain ⟨i,hi,rfl⟩ := hv
  obtain ⟨j,hj,rfl⟩ := hw
  have hh : i ≠ j := fun h => hne (congrArg P.atV h)
  rcases lt_or_gt_of_ne hh with h|h
  · exact ⟨false,i,j,h,hj,rfl,rfl⟩
  · refine ⟨true,P.len-i,P.len-j,by omega,by omega,?_,?_⟩ <;>
      simp [turn, Nat.sub_sub_self hi, Nat.sub_sub_self hj]

lemma reach (hi : i < j) (hj : j ≤ P.len) (b : Bool) :
    ∃ p : G.Walk (P.turn b i) (P.turn b j), p.length = j-i := by
  have hh := P.stretch b i (j-i) (by omega)
  rw [show i+(j-i)=j by omega] at hh
  obtain ⟨p,hp,_⟩ := hh
  exact ⟨p,hp⟩

lemma leave (hi : i < j) (hj : j ≤ P.len) (b : Bool)
    (hne : P.turn b i ≠ P.turn b j) :
    ∃ p : G.Walk (P.turn b (i+1)) (P.turn b j),
      p.length + 1 = j-i ∧ P.turn b i ∉ p.support := by
  have hh := P.stretch b (i+1) (j-(i+1)) (by omega)
  rw [show i+1+(j-(i+1))=j by omega] at hh
  obtain ⟨p,hp,ht⟩ := hh
  refine ⟨p,by omega,?_⟩
  intro he
  obtain ⟨a,ha,ha',he⟩ := ht _ he
  by_cases h : a = j
  · exact hne (h ▸ he)
  · have := P.distinct (by omega) (by omega) (by omega) he.symm
    omega

end LinearArboricity.Terminal.Sequence
