import LinearArboricity.WaitingOverlap

/-! No real passage of the indicated bounded length is closed. -/

open Finset SimpleGraph
open scoped Classical

namespace LinearArboricity.Terminal.Sequence
open Directions

variable {V A : Type*} {G : SimpleGraph V} {P Q : Sequence G}
    {π : Continuation V A} {x : V → A} {i j m l : ℕ}

lemma loop_long (hg : Girth G l) (hn : 2 < P.len) (hc : P.atV 0 = P.atV P.len) :
    l < P.len := by
  have ha := P.adj 0 (by omega)
  have hb := P.adj (P.len-1) (by omega)
  rw [show P.len-1+1=P.len by omega,← hc] at hb
  have hh := P.stretch false 1 (P.len-2) (by omega)
  rw [show 1+(P.len-2)=P.len-1 by omega] at hh
  obtain ⟨p,hp,ht⟩ := hh
  have hu : P.atV 0 ∉ p.support := by
    intro he
    obtain ⟨k,hk,hk',he⟩ := ht _ he
    have := P.simple k 0 hk (by omega) (by omega) he.symm
    omega
  have hv : P.atV 1 ≠ P.atV (P.len-1) :=
    fun h => (show (1:ℕ) ≠ P.len-1 by omega) (P.simple _ _ (by omega) (by omega) (by omega) h)
  have := hg.fork ha hb.symm hv p hu
  omega

structure Clear (G : SimpleGraph V) (π : Continuation V A) (x : V → A)
    (l m : ℕ) : Prop where
  girth : Girth G (16*l)
  proper : ∀ u v, ¬ π.link v (x v) u u
  avoids : ∀ P : Sequence G, close l m P → ¬ P.passage π x

lemma Clear.open_ends (h : Clear G π x l m) (hp : P.passage π x)
    (hn : 0 < P.len) (hm : P.len ≤ m) : P.atV 0 ≠ P.atV P.len := by
  intro hc
  have hh : 2 < P.len := by
    by_contra! h'
    rcases (show P.len = 1 ∨ P.len = 2 by omega) with h1|h2
    · rw [h1] at hc
      exact (P.adj 0 hn).ne hc
    · rw [h2] at hc
      have hh : π.link (P.atV 1) (x (P.atV 1)) (P.atV 0) (P.atV 2) := hp 1 (by omega) (by omega)
      rw [← hc] at hh
      exact h.proper _ _ hh
  have hs := loop_long h.girth hh hc
  have he : ∃ p : G.Walk (P.atV 0) (P.atV P.len), p.length ≤ l := by
    rw [hc]
    exact ⟨.nil,Nat.zero_le _⟩
  exact h.avoids P ⟨hs.le,hm,he⟩ hp

end LinearArboricity.Terminal.Sequence
