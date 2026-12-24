import LinearArboricity.WaitingHalveAccounts

/-! The two real edge sets account for the original group. -/

open Finset SimpleGraph
open scoped Classical

namespace LinearArboricity.Channel
open Balance Splitting

universe u

variable {V I : Type u} [Fintype V] {L : I → SimpleGraph V} {F : I → Bool → SimpleGraph V}

theorem divide (hp : ∀ i v w, (L i).Adj v w ↔ ∃! b, (F i b).Adj v w)
    (hs : ∀ i b, F i b ≤ L i) (i : I) :
    Divide (edgeList (L i)) (fun b => edgeList (F i b)) := by
  intro e b
  induction e using Sym2.inductionOn with
  | _ x y =>
    simp only [mem_list,mem_edgeSet]
    constructor
    · intro he
      have hh := hs i b he
      exact ⟨hh,fun hn => by
        have h := ((hp i _ _).mp hh).unique he hn
        cases b <;> contradiction⟩
    · rintro ⟨he,hn⟩
      obtain ⟨a,ha,_⟩ := (hp i _ _).mp he
      cases a <;> cases b <;> first | exact ha | exact (hn ha).elim

end LinearArboricity.Channel
