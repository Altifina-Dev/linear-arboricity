import LinearArboricity.Lifted
import LinearArboricity.SideCount

/-! Initial orientation of the real and virtual edges. The category
of kernel edges is kept separate. The other categories are arbitrary. -/

open Finset SimpleGraph
open scoped Classical

namespace LinearArboricity.Splitting
open Signs

universe u v
variable {V : Type u} {C : Type v} [Fintype V] [Fintype C]
    {G H : SimpleGraph V} {k d : ℕ} {x y : V} {c : C} {cat : V → V → C}

variable {U : Finset V} {E : Finset (Sym2 V)} {o : V → V → Bool}

noncomputable def classify (H : SimpleGraph V) (U : Finset V) (cat : V → V → C)
    (x y : V) : Option C :=
  if s(x,y) ∈ kernelSet H U then none else some (cat x y)

omit [Fintype C] in
theorem classify_none (h : H ≤ G) (hx : x ∈ U) (cat : V → V → C) :
    ((G.neighborFinset x).filter (fun y => classify H U cat x y = none)) =
      H.neighborFinset x ∩ U := by
  ext y
  simp only [mem_filter,mem_inter,mem_neighborFinset,classify]
  by_cases he : s(x,y) ∈ kernelSet H U
  · obtain ⟨ha,_,hy⟩ := mem_kernelSet.mp he
    simp [he,ha,hy,h ha]
  · have hh : ¬(H.Adj x y ∧ y ∈ U) := fun h' => he (mem_kernelSet.mpr ⟨h'.1,hx,h'.2⟩)
    simp [he,hh]

omit [Fintype C] in
theorem lifted_degree (h : H ≤ G) (cat : V → V → C) (o : V → V → Bool) (i : Copy U) :
    (lifted U o H (kernelSet H U)).degree i =
      ((G.neighborFinset (original i)).filter
        (fun y => classify H U cat (original i) y = none ∧ o (original i) y = i.2)).card := by
  let L := lifted U o H (kernelSet H U)
  let Y := (G.neighborFinset (original i)).filter
    (fun y => classify H U cat (original i) y = none ∧ o (original i) y = i.2)
  have he : (L.neighborFinset i).image original = Y := by
    ext y
    constructor
    · intro hy
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
      have ha := (mem_neighborFinset _ _ _).mp hj
      exact mem_filter.mpr ⟨(mem_neighborFinset _ _ _).mpr (h ha.1),if_pos ha.2.1,ha.2.2.1⟩
    · intro hy
      obtain ⟨_,hc,ho⟩ := mem_filter.mp hy
      have ht : s(original i,y) ∈ kernelSet H U := by
        by_contra hn
        simp [classify,hn] at hc
      obtain ⟨ha,_,hu⟩ := mem_kernelSet.mp ht
      exact mem_image.mpr ⟨(⟨y,hu⟩,o y (original i)),
        (mem_neighborFinset _ _ _).mpr ⟨ha,ht,ho,rfl⟩,rfl⟩
  have hh := congrArg Finset.card he
  rw [card_image_of_injOn] at hh
  · exact hh
  · intro j hj l hl he
    exact (lift_projection o (Subset.refl (kernelSet H U))).unique j i l i
      ((mem_neighborFinset _ _ _).mp hj).symm ((mem_neighborFinset _ _ _).mp hl).symm he rfl

end LinearArboricity.Splitting
