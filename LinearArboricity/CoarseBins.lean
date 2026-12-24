import LinearArboricity.Occupied
import LinearArboricity.NestedSplit

/-! The distinguished bin is the set of occupied kernel positions.
Other bins can encode either virtual edges or real edge categories. -/

open Finset SimpleGraph
open scoped Classical

namespace LinearArboricity.Splitting
open Potential

universe u v
variable {V : Type u} [Fintype V] {C : Type v} [Fintype C]
    {G H : SimpleGraph V} {U X : Finset V} {o : V → V → Bool}
    {T E Y M : Finset (Sym2 V)} {c : V → V → C} {e : Sym2 V}
    {i j : Bool} {x y : V} {k d K : ℕ}

variable {b : Sym2 V → Bool} {α : ℝ} {f : Sym2 V → ℝ} {p : C}

noncomputable def code (E : Finset (Sym2 V)) (o : V → V → Bool)
    (c : V → V → C) (i : Bool) (e : Sym2 V) : V × Option C :=
  (extremity o i e,if e ∈ E then none else some (c (extremity o i e) (extremity o (!i) e)))

noncomputable def category (T E : Finset (Sym2 V)) (o : V → V → Bool)
    (c : V → V → C) (x : V) (i : Bool) (p : C) :=
  (occupied T o x i).filter (fun e => e ∉ E ∧ c x (extremity o (!i) e) = p)

omit [Fintype V] [Fintype C] in
theorem code_main (h : E ⊆ T) :
    Balance.fiber (T \ M) (code E o c i) (x,none) = occupied E o x i \ M := by
  ext e
  have he : e ∈ E → e ∈ T := fun ht => h ht
  simp only [Balance.fiber,mem_filter,mem_sdiff,mem_occupied,code,Prod.mk.injEq]
  by_cases hh : e ∈ E <;> simp [hh]
  all_goals tauto

omit [Fintype V] [Fintype C] in
theorem code_other (h : ∀ e ∈ T, e ∈ M → e ∈ E) :
    Balance.fiber (T \ M) (code E o c i) (x,some p) = category T E o c x i p := by
  ext e
  have he := h e
  simp only [Balance.fiber,mem_filter,mem_sdiff,mem_occupied,code,Prod.mk.injEq,category]
  by_cases hh : e ∈ E
  · simp [hh]
  by_cases hx : extremity o i e = x
  · simp [hh,hx]
    tauto
  · simp [hx]

omit [Fintype V] [Fintype C] in
theorem code_vertex :
    Balance.fiber (T \ M) (Prod.fst ∘ code E o c i) x = occupied T o x i \ M :=
  occupied_sdiff T M o x i

omit [Fintype V] in
theorem piece_main (hs : E ⊆ T) :
    occupied (Balance.piece (T \ M) b j ∩ E) o x i =
      Balance.piece (occupied E o x i \ M) b j := by
  ext e
  have he : e ∈ E → e ∈ T := fun ht => hs ht
  simp only [Balance.piece,mem_sdiff,mem_occupied,mem_filter,mem_inter]
  tauto

omit [Fintype V] [Fintype C] in
theorem piece_other (hm : ∀ e ∈ T, e ∈ M → e ∈ E) :
    category (Balance.piece (T \ M) b j) E o c x i p =
      Balance.piece (category T E o c x i p) b j := by
  ext e
  have he := hm e
  simp only [category,Balance.piece,mem_sdiff,mem_occupied,mem_filter]
  tauto

end LinearArboricity.Splitting
