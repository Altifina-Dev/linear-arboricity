import LinearArboricity.WaitingDirectionBound

/-! Indexed walks for the return lemma. The end may coincide with the
base, but every internal vertex is visited only once. -/

open Finset SimpleGraph
open scoped Classical

namespace LinearArboricity.Terminal
open Directions

variable {V A : Type*} {G : SimpleGraph V} {s : ℕ}

structure Sequence (G : SimpleGraph V) where
  len : ℕ
  atV : ℕ → V
  adj : ∀ i, i < len → G.Adj (atV i) (atV (i+1))
  simple : ∀ i j, 0 < i → i < len → j ≤ len → atV i = atV j → i = j

namespace Sequence

variable (P : Sequence G)

def turn (b : Bool) (k : ℕ) : V := P.atV (if b then P.len-k else k)

lemma adjacent (b : Bool) (i : ℕ) (hi : i < P.len) :
    G.Adj (P.turn b i) (P.turn b (i+1)) := by
  cases b
  · exact P.adj i hi
  · simpa only [turn,if_true,show P.len-(i+1)+1=P.len-i by omega] using
      (P.adj (P.len-(i+1)) (by omega)).symm

lemma distinct {b : Bool} {i j : ℕ} (hi : 0 < i) (hi' : i < P.len) (hj : j ≤ P.len)
    (he : P.turn b i = P.turn b j) : i = j := by
  cases b
  · exact P.simple i j hi hi' hj he
  · have hh := P.simple (P.len-i) (P.len-j) (by omega) (by omega) (by omega) he
    omega

noncomputable def inside := (Ioo 0 P.len).image P.atV

lemma internal (b : Bool) {i : ℕ} (hi : 0 < i) (hi' : i < P.len) :
    P.turn b i ∈ P.inside := by
  unfold inside turn
  refine mem_image.mpr ⟨_,mem_Ioo.mpr ?_,rfl⟩
  split <;> omega

lemma choose_side {v : V} (hv : v ∈ P.inside) (hl : 2*s ≤ P.len) :
    ∃ (b : Bool) (k : ℕ), 0 < k ∧ k < P.len ∧ k+s ≤ P.len ∧ P.turn b k = v := by
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hv
  obtain ⟨hi,hi'⟩ := mem_Ioo.mp hi
  by_cases h : i+s ≤ P.len
  · exact ⟨false,i,hi,hi',h,rfl⟩
  · exact ⟨true,P.len-i,by omega,by omega,by omega,by simp [turn,show P.len-(P.len-i)=i by omega]⟩

lemma stretch (b : Bool) (a n : ℕ) (hn : a+n ≤ P.len) :
    ∃ p : G.Walk (P.turn b a) (P.turn b (a+n)), p.length = n ∧
      ∀ z ∈ p.support, ∃ i, a ≤ i ∧ i ≤ a+n ∧ z = P.turn b i := by
  induction n generalizing a with
  | zero =>
    refine ⟨.nil,rfl,?_⟩
    intro z hz
    exact ⟨a,le_rfl,le_rfl,by simpa using hz⟩
  | succ n ih =>
    rw [show a+(n+1)=a+1+n by omega]
    obtain ⟨p,hp,ht⟩ := ih (a+1) (by omega)
    refine ⟨.cons (P.adjacent b a (by omega)) p, by simp [hp],?_⟩
    intro z hz
    rcases List.mem_cons.mp hz with he|he
    · exact ⟨a,le_rfl,by omega,he⟩
    · obtain ⟨i,hi,hj,he⟩ := ht z he
      exact ⟨i,by omega,hj,he⟩

noncomputable def tailPath (b : Bool) (s : ℕ) :=
  ((Ioo (P.len-s) P.len).image (P.turn b))

lemma avoids (b : Bool) {i : ℕ} (hi : 0 < i) (hi' : i+s ≤ P.len) :
    P.turn b i ∉ P.tailPath b s := by
  intro he
  obtain ⟨j,hj,h⟩ := mem_image.mp he
  obtain ⟨hj,hj'⟩ := mem_Ioo.mp hj
  have hh := P.distinct (by omega) hj' (by omega) h
  omega

end Sequence

end LinearArboricity.Terminal
