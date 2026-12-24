import LinearArboricity.TurnLocal

/-! The two slots of the current request are separated from all
other positions at the vertex. -/

open Finset SimpleGraph
open scoped Classical

namespace LinearArboricity.Channel.Turn
open Signs Fragments Separation Splitting

universe u

variable {V J I U : Type u} [Fintype V] [Fintype J] [Fintype I] [Fintype U]
    {l : Labels U J I V} {H : I → SimpleGraph V} {R : I → V → Finset V}
    {o : I → V → V → Bool} {k : ℕ}

variable (l H R o k)
variable (i : I) (x : V)

noncomputable def holes := univ.filter (fun t : Fin (2*k) => t.val < gaps l H k i x)

noncomputable def positions : Finset (Dart I V U J k) :=
  ((H i).neighborFinset x).image (actual k i x) ∪
    (rows l i x).image Sum.inl ∪ (holes l H k i x).image (vacancy k i x)

variable {l H R o k}

theorem Suitable.at_pair (h : Suitable l H R o k) (i : I) (x : V) :
    atEnd (ends l R k) (wires l H k) (base i x true) false =
      (R i x).image (actual k i x) := by
  ext a
  rcases a with z|⟨j,y,v⟩|⟨j,y,t⟩|⟨j,d⟩
  · simp [actual,atEnd,ends,base]
  · have hh (hv : v ∈ R i x) := (mem_neighborFinset _ _ _).mp ((h.asks i).sub _ hv)
    simp [actual,atEnd,mem_wires,valid,ends,base]
    grind
  · simp [actual,atEnd,ends,base]
  · simp [actual,atEnd,ends,idle,base]

variable (l H R k)

theorem at_both :
    atEnd (ends l R k) (wires l H k) (base i x false) false ∪
      atEnd (ends l R k) (wires l H k) (base i x true) false = positions l H k i x := by
  ext a
  rcases a with z|⟨j,y,v⟩|⟨j,y,t⟩|⟨j,d⟩
  · simp [positions,atEnd,mem_wires,valid,ends,base,rows,actual,vacancy]
  · simp [positions,atEnd,mem_wires,valid,ends,base,actual,vacancy]
    grind
  · simp [positions,atEnd,mem_wires,valid,ends,base,holes,actual,vacancy]
    grind
  · simp [positions,atEnd,ends,base,idle,actual,vacancy]

theorem apart :
    Disjoint (atEnd (ends l R k) (wires l H k) (base i x false) false)
      (atEnd (ends l R k) (wires l H k) (base i x true) false) := by
  apply disjoint_left.mpr
  intro a hu hv
  simp only [atEnd,mem_filter] at hu hv
  have he := hu.2.symm.trans hv.2
  simp [base] at he

end LinearArboricity.Channel.Turn
