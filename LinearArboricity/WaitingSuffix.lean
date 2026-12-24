import LinearArboricity.WaitingSequence

/-! Under the girth condition a short unseen suffix is determined by
its two endpoints. -/

open Finset SimpleGraph
open scoped Classical

namespace LinearArboricity.Terminal.Sequence
open Directions

variable {V A : Type*} {G : SimpleGraph V} {s : ℕ} {P Q : Sequence G}
    {i k : ℕ} {b : Bool}

lemma suffix (h : 0 < i) (hi : i < P.len) (hs : P.len ≤ i+s) (b : Bool) :
    P.turn b P.len ∈ labels G {P.turn b P.len} (s-1) (P.turn b i) (P.turn b (i+1)) := by
  have hw := P.stretch b (i+1) (P.len-(i+1)) (by omega)
  rw [show i+1+(P.len-(i+1)) = P.len by omega] at hw
  obtain ⟨p,hp,ht⟩ := hw
  refine mem_filter.mpr ⟨mem_singleton_self _,p,by omega,?_⟩
  intro hu
  obtain ⟨j,hj,hj',he⟩ := ht _ hu
  have hh := P.distinct h hi hj' he
  omega

lemma suffix_unique (hg : Girth G (2*s)) (hl : P.len = Q.len)
    (ht : P.turn b P.len = Q.turn b Q.len) (h : 0 < i)
    (hi : i < P.len) (hs : P.len ≤ i+s) (he : P.turn b i = Q.turn b i) :
    P.turn b (i+1) = Q.turn b (i+1) := by
  have hp := suffix h hi hs b
  rw [he,ht] at hp
  have hq := suffix (P := Q) (s := s) h (by omega) (by omega) b
  have ha := P.adjacent b i hi
  rw [he] at ha
  by_contra hn
  exact disjoint_left.mp (hg.disjoint (n := s-1) (by omega) ha
    (Q.adjacent b i (by omega)) hn) hp hq

lemma oriented_eq (hl : P.len = Q.len)
    (he : ∀ i, i ≤ P.len → P.turn b i = Q.turn b i) :
    ∀ i, i ≤ P.len → P.atV i = Q.atV i := by
  intro i hi
  cases b
  · exact he i hi
  · simpa only [turn,if_true,← hl,show P.len-(P.len-i)=i by omega] using
      he (P.len-i) (by omega)

end LinearArboricity.Terminal.Sequence
