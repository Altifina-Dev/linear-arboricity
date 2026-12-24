import LinearArboricity.TurnComponent
import LinearArboricity.ComponentHits
import LinearArboricity.Defects

/-! The free vertices take all defects except those in closed
components. Each remaining component is indexed by a group and
a set of incident darts. -/

open Finset SimpleGraph
open scoped Classical

namespace LinearArboricity.Channel.Turn
open Signs Fragments Separation Splitting

universe u

variable {V J I U : Type u} [Fintype V] [Fintype J] [Fintype I] [Fintype U]
    {l : Labels U J I V} {H : I → SimpleGraph V} {R : I → V → Finset V}
    {o : I → V → V → Bool} {k : ℕ}

variable {S : Finset (Dart I V U J k)} {i : I} {x y : V} {j : J}
    {X : Finset V} {e : Sym2 V}

variable (l H R k)

def Firm (i : I) (S : Finset (Dart I V U J k)) :=
  Component (ends l R k) (wires l H k) S ∧
  ¬Incident (ends l R k) S (idle i) ∧ (vertices l R S i).Nonempty

abbrev Cell := {z : I × Finset (Dart I V U J k) // Firm l H R k z.1 z.2}

variable {l H R k}

noncomputable def targets (X : Finset V) (z : Cell l H R k) :=
  candidates (plain (H z.val.1) (R z.val.1)) (vertices l R z.val.2 z.val.1) X

theorem hits (z : Cell l H R k) (he : e ∈ targets X z) :
    e ∈ (H z.val.1).edgeSet ∧ (∀ x ∈ e, x ∉ X) ∧
      Incident (ends l R k) z.val.2 (center z.val.1 e) := by
  obtain ⟨x,y⟩ := e
  have ha := mem_edgeFinset.mp he
  change (plain (H z.val.1) (R z.val.1)).Adj x y ∧
    x ∈ vertices l R z.val.2 z.val.1 \ X ∧ y ∈ vertices l R z.val.2 z.val.1 \ X at ha
  obtain ⟨hb,hx,hy⟩ := ha
  have ht := present z.property.1 (mem_sdiff.mp hx).1 hb
  refine ⟨hb.1,?_,_,ht,true,rfl⟩
  intro u hu
  rcases Sym2.mem_iff.mp hu with rfl|rfl
  · exact (mem_sdiff.mp hx).2
  · exact (mem_sdiff.mp hy).2

theorem same_cell {z w : Cell l H R k} (h : z.val.1 = w.val.1)
    {v : Point I V J} (hz : Incident (ends l R k) z.val.2 v)
    (hw : Incident (ends l R k) w.val.2 v) : z = w :=
  Subtype.ext (Prod.ext h (z.property.1.unique w.property.1 hz hw))

noncomputable def ports (z : Cell l H R k) :=
  family l R z.val.2 z.val.1

theorem shared_port {z w : Cell l H R k} (h : z.val.1 = w.val.1)
    (hz : j ∈ ports z) (hw : j ∈ ports w) : z = w := by
  apply same_cell h (mem_filter.mp hz).2
  rw [h]
  exact (mem_filter.mp hw).2

theorem shared_target (hu : ∀ i j e, e ∈ (H i).edgeSet → e ∈ (H j).edgeSet → i = j)
    {z w : Cell l H R k} (hz : e ∈ targets X z) (hw : e ∈ targets X w) : z = w := by
  have he := hu _ _ _ (hits z hz).1 (hits w hw).1
  apply same_cell he (hits z hz).2.2
  rw [he]
  exact (hits w hw).2.2

end LinearArboricity.Channel.Turn
