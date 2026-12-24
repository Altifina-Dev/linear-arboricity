import LinearArboricity.CutTransferAlternate

/-! The two alternating matchings of one switch. -/

open Finset Equiv
open scoped Classical

namespace LinearArboricity.Cut.Router

open Quad

variable {U : Type*} {E : U → U → Prop} {A B S : Finset U} {n k : ℕ}

structure Switch (E : U → U → Prop) (A B S : Finset U) where
  size : ℕ
  two : 2 ≤ size
  even : size%2 = 0
  u : Fin size → U
  v : Fin size → U
  left : ∀ j, u j ∈ A
  right : ∀ j, v j ∈ B
  inside : ∀ j, u j ∈ S
  within : ∀ j, v j ∈ S
  distinct : Function.Injective u
  separate : Function.Injective v
  straight : ∀ j, E (u j) (v j)
  shifted : ∀ j, E (u (cyclic two (j.val+1))) (v j)

theorem switch_first {x : U} {P : List U} (hd : Disjoint A B)
    (h : Circuit (both E A B) S x P) (hx : x ∈ A) (he : (P.length+1)%4 = 0) :
    Nonempty (Switch E A B S) := by
  let n := (P.length+1)/2
  have hn : 2 ≤ n := by unfold n; omega
  have hn' : P.length+1 = 2*n := by unfold n; omega
  obtain ⟨u,v,hu,hi,hj,hs,ht,h₁,h₂⟩ := alternate h hn hn'
  have step (i : Fin n) (ha : u i ∈ A) : v i ∈ B ∧ E (u i) (v i) :=
    ((h₁ i).resolve_right (fun h ↦ disjoint_left.mp hd ha h.1)).2
  have next (i : Fin n) (ha : v i ∈ B) :
      u (cyclic hn (i.val+1)) ∈ A ∧ E (u (cyclic hn (i.val+1))) (v i) :=
    ((h₂ i).resolve_left (fun h ↦ disjoint_left.mp hd h.1 ha)).2
  have hl (i : Fin n) : u i ∈ A := by
    obtain ⟨j,hj⟩ := i
    induction j with
    | zero =>
      have hh : cyclic hn 0 = ⟨0,hj⟩ := Fin.ext (Nat.zero_mod _)
      rwa [← hh,hu]
    | succ j ih =>
      have hh : cyclic hn (j+1) = ⟨j+1,hj⟩ := Fin.ext (Nat.mod_eq_of_lt hj)
      rw [← hh]
      exact (next ⟨j,by omega⟩ (step _ (ih (by omega))).1).1
  have hr i := (step i (hl i)).1
  exact ⟨⟨n,hn,by omega,u,v,hl,hr,hs,ht,hi,hj,
    fun i ↦ (step i (hl i)).2, fun i ↦ (next i (hr i)).2⟩⟩

theorem make_switch {x : U} {P : List U} (hd : Disjoint A B)
    (h : Circuit (both E A B) S x P) (he : (P.length+1)%4 = 0) :
    Nonempty (Switch E A B S) := by
  cases P with
  | nil => simp at he
  | cons y P =>
    rcases (List.isChain_cons_cons.mp h.chain).1 with hx | hy
    · exact switch_first hd h hx.1 he
    · exact switch_first hd h.rotate hy.2.1 (by simpa using he)

end LinearArboricity.Cut.Router
