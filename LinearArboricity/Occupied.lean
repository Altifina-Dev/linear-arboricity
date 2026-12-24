import LinearArboricity.Paired
import LinearArboricity.BinPieces

/-! Edges occupying one copy, before and after a restriction. -/

open Finset SimpleGraph
open scoped Classical

namespace LinearArboricity.Splitting
open Potential

universe u v
variable {V : Type u} [Fintype V] {C : Type v} [Fintype C]
    {G H : SimpleGraph V} {U X : Finset V} {o : V → V → Bool}
    {T E Y M : Finset (Sym2 V)} {c : V → V → C} {e : Sym2 V}
    {i j : Bool} {x y : V} {k d K : ℕ}

noncomputable def occupied (T : Finset (Sym2 V)) (o : V → V → Bool) (x : V) (i : Bool) :=
  Balance.fiber T (extremity o i) x

omit [Fintype V] in
theorem mem_occupied : e ∈ occupied T o x i ↔ e ∈ T ∧ extremity o i e = x := by
  simp [occupied,Balance.fiber]

omit [Fintype V] in
theorem occupied_inter (T E : Finset (Sym2 V)) (o : V → V → Bool) (x : V) (i : Bool) :
    occupied (T ∩ E) o x i = occupied T o x i ∩ E := by
  ext e
  simp only [mem_occupied,mem_inter]
  tauto

omit [Fintype V] in
theorem occupied_sdiff (T E : Finset (Sym2 V)) (o : V → V → Bool) (x : V) (i : Bool) :
    occupied (T \ E) o x i = occupied T o x i \ E := by
  ext e
  simp only [mem_occupied,mem_sdiff]
  tauto

theorem at_occupied (h : E ⊆ kernelSet H U) (ho : DirectedSet E o) (p : Copy U) :
    atCopy (lifted U o H E) original p = occupied E o (original p) p.2 := by
  ext e
  rw [at_lift h,mem_occupied]
  constructor
  · rintro ⟨he,y,hy,rfl⟩
    exact ⟨he,(ho.at_end he hy).1⟩
  · rintro ⟨he,hx⟩
    refine ⟨he,extremity o (!p.2) e,?_,?_⟩
    · rw [← hx,ho.oriented he]
    · rw [← hx,extremity_edge]

theorem occupied_empty (h : E ⊆ kernelSet H U) (hx : x ∉ U) :
    occupied E o x i = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro e he
  obtain ⟨he,hx'⟩ := mem_occupied.mp he
  apply hx
  rw [← hx']
  apply (mem_filter.mp (h he)).2
  exact (congrArg (fun z => extremity o i e ∈ z) (extremity_edge o i e)).mp
    (Sym2.mem_iff.mpr (Or.inl rfl))

omit [Fintype V] in
theorem occupied_sub (h : E ⊆ T) : occupied E o x i ⊆ occupied T o x i :=
  fun _ he => mem_occupied.mpr (And.imp_left (fun h' => h h') (mem_occupied.mp he))

end LinearArboricity.Splitting
