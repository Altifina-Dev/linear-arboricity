import LinearArboricity.RealEdge

/-! Building the copy graph on the two copies of each kernel vertex.
Any choice of one copy at each end gives a projection. -/

open Finset SimpleGraph
open scoped Classical

namespace LinearArboricity.Splitting
open Signs

universe u v
variable {V : Type u} {C : Type v} [Fintype V] [Fintype C]
    {G H : SimpleGraph V} {k d : ℕ} {x y : V} {c : C} {cat : V → V → C}

variable {U : Finset V} {E : Finset (Sym2 V)} {o : V → V → Bool}

abbrev Copy (U : Finset V) := ↥U × Bool

def original (i : Copy U) : V := i.1.val

noncomputable def kernelSet (H : SimpleGraph V) (U : Finset V) :=
  H.edgeFinset.filter (fun e => ∀ x ∈ e, x ∈ U)

def lifted (U : Finset V) (o : V → V → Bool) (H : SimpleGraph V)
    (E : Finset (Sym2 V)) : SimpleGraph (Copy U) where
  Adj i j := H.Adj (original i) (original j) ∧ edge original i j ∈ E ∧
    o (original i) (original j) = i.2 ∧ o (original j) (original i) = j.2
  symm i j h := ⟨h.1.symm,(show edge original i j = edge original j i from Sym2.eq_swap) ▸
    h.2.1,h.2.2.2,h.2.2.1⟩
  loopless _ h := h.1.ne rfl

theorem mem_kernelSet : s(x,y) ∈ kernelSet H U ↔ H.Adj x y ∧ x ∈ U ∧ y ∈ U := by
  simp [kernelSet,Sym2.mem_iff,or_imp,forall_and]

theorem lift_projection (o : V → V → Bool) (h : E ⊆ kernelSet H U) :
    Projection H E (lifted U o H E) original := by
  refine ⟨fun _ _ ha => ha.1,fun _ _ ha => ha.2.1,?_,?_⟩
  · intro e he
    obtain ⟨x,y,rfl⟩ : ∃ x y, e = s(x,y) := Sym2.inductionOn e fun x y => ⟨x,y,rfl⟩
    obtain ⟨ha,hx,hy⟩ := mem_kernelSet.mp (h he)
    exact ⟨(⟨x,hx⟩,o x y),(⟨y,hy⟩,o y x),⟨ha,he,rfl,rfl⟩,rfl⟩
  · intro i j k l ha hb hi hj
    refine Prod.ext (Subtype.ext hi) ?_
    exact ha.2.2.1.symm.trans ((congrArg₂ o hi hj).trans hb.2.2.1)

theorem at_lift (h : E ⊆ kernelSet H U) (i : Copy U) (e : Sym2 V) :
    e ∈ atCopy (lifted U o H E) original i ↔
      e ∈ E ∧ ∃ y, o (original i) y = i.2 ∧ s(original i,y) = e := by
  constructor
  · intro he
    obtain ⟨j,hj,rfl⟩ := at_copy he
    have ha := (mem_neighborFinset _ _ _).mp hj
    exact ⟨ha.2.1,original j,ha.2.2.1,rfl⟩
  · rintro ⟨he,y,hy,rfl⟩
    obtain ⟨ha,_,hu⟩ := mem_kernelSet.mp (h he)
    exact mem_image.mpr ⟨(⟨y,hu⟩,o y (original i)),
      (mem_neighborFinset _ _ _).mpr ⟨ha,he,hy,rfl⟩,rfl⟩

end LinearArboricity.Splitting
