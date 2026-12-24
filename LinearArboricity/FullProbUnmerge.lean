import LinearArboricity.Signs

/-! Restore the original endpoints before erasing loops. If two
successive states no longer agree after unmerging the free leaves,
both endpoints are free, so this is a valid place to split the route. -/

open Finset
open scoped Classical

namespace LinearArboricity.FullProb

open Signs

variable {V E : Type*} {g : Ends E V} {S : Finset E} {c : Ends E Bool} {P : V → Prop} {x : V}

noncomputable def collapse (P : V → Prop) (x : V) (a : V × Bool) :=
  (if P a.1 then x else a.1,a.2)

lemma collapse_free (hx : P x) {a : V × Bool} :
    (collapse P x a).1 = x ↔ P a.1 := by
  by_cases ha : P a.1
  · simp [collapse,ha]
  have hn : a.1 ≠ x := fun he => ha (he.symm ▸ hx)
  simp [collapse,ha,hn]

lemma mismatch (hx : P x) {a b : V × Bool} (he : collapse P x a = collapse P x b)
    (hn : a ≠ b) : P a.1 ∧ P b.1 := by
  have hh : P a.1 ↔ P b.1 := by rw [← collapse_free hx,he,collapse_free hx]
  by_cases h : P a.1
  · exact ⟨h,hh.mp h⟩
  have h' := mt hh.mpr h
  have ha : collapse P x a = a := by simp [collapse,h]
  have hb : collapse P x b = b := by simp [collapse,h']
  exact (hn (ha.symm.trans (he.trans hb))).elim

def OpenChain (P : V → Prop) (g : Ends E V) (c : Ends E Bool) (l : List (Signed E)) :=
  ∃ a b : V × Bool, P a.1 ∧ P b.1 ∧ Chain (before g c) (after g c) a l b

lemma cut_at_leaves {a b : V × Bool} {l : List (Signed E)} (hx : P x)
    (h : Chain (before (merge P x g) c) (after (merge P x g) c) a l b) (hb : b.1 = x) :
    ∃ (p : List (Signed E)) (C : List (List (Signed E))) (u w : V × Bool),
      p ++ C.flatten = l ∧ collapse P x u = a ∧ P w.1 ∧ Chain (before g c) (after g c) u p w ∧
        ∀ r ∈ C, OpenChain P g c r := by
  induction h with
  | nil a =>
    have hp : P a.1 := hb.symm ▸ hx
    exact ⟨[],[],a,a,rfl,by simp [collapse,hp,← hb],hp,.nil _,by simp⟩
  | @cons e l z h ih =>
    obtain ⟨p,C,u,w,hl,hu,hw,hp,hC⟩ := ih hb
    change collapse P x u = collapse P x (after g c e) at hu
    by_cases he : u = after g c e
    · subst u
      exact ⟨e::p,C,_,w,by simp [hl],rfl,hw,.cons hp,hC⟩
    obtain ⟨hu',he'⟩ := mismatch hx hu he
    refine ⟨[e],p::C,before g c e,after g c e,by simp [hl],rfl,he',.cons (.nil _),?_⟩
    intro r hr
    rcases List.mem_cons.mp hr with rfl|hr
    · exact ⟨_,_,hu',hw,hp⟩
    exact hC _ hr

lemma unmerge {i j : Bool} {l : List (Signed E)} (hx : P x)
    (h : Chain (before (merge P x g) c) (after (merge P x g) c) (x,i) l (x,j)) :
    ∃ C : List (List (Signed E)), C.flatten = l ∧ ∀ r ∈ C, OpenChain P g c r := by
  obtain ⟨p,C,u,w,hl,hu,hw,hp,hC⟩ := cut_at_leaves hx h rfl
  refine ⟨p::C,hl,?_⟩
  intro r hr
  rcases List.mem_cons.mp hr with rfl|hr
  · exact ⟨u,w,(collapse_free hx).mp (congrArg Prod.fst hu),hw,hp⟩
  exact hC _ hr

end LinearArboricity.FullProb
