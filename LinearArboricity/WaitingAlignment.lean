import LinearArboricity.WaitingZoneCover

/-! The link graph supplies exactly the connected sets needed in
the passage argument. -/

open Finset SimpleGraph
open scoped Classical

namespace LinearArboricity.Terminal.Links
open Signs Directions Sequence

attribute [local instance 2500] sigmaEq

universe u

variable {V : Type u} {E : Type*} {g : Ends E V} {c : Ends E Bool}
    {X Y S R F : Finset E} {r : ℕ} {u v : V} {e f : E} {s : E → Bool}
    {hub : V → Prop} {a : E → Bool}

lemma ordinary_edge (hr : 2 ≤ r) (he : e ∈ ordinary g R r) :
    endpoints g e ∈ (graph g (ordinary g R r)).edgeSet := by
  rw [graph,edgeSet_fromEdgeSet]
  exact ⟨mem_image_of_mem _ he,fun hh => distinct (by omega : 1 ≤ r) he
    (Sym2.mk_isDiag_iff.mp hh)⟩

lemma pair_proper (hr : 2 ≤ r) (W : Twins V (Signs.Dart E)) (y : V → W.Choice)
    (u v : V) : ¬ (continuation g R hr W).link v (y v) u u := by
  rintro ⟨a,b,ha,hb,hp⟩
  have he := Direct.unique hr ha hb
  subst b
  rcases hp with h|h <;> exact Twins.positive_only h h

variable [Fintype V]
variable (h : ∀ v, hub v → ∑ e ∈ F ∪ R, contribution g c v e (s e) = 0)
    (x : V → (from_signs g c (F ∪ R) s hub h).Choice)

noncomputable def largeHub (g : Ends E V) (S : Finset E) (hub : V → Prop) (L : ℝ) :=
  fun v => hub v ∧ L ≤ Signs.degree g S v

noncomputable def fragile (L : ℝ) (r : ℕ) (a : E → Bool) (T : Finset (Link h)) :=
  (incidence h x).bad (F ∪ exceptional g R r) T
    (restrictedLinks h x L (F ∪ exceptional g R r) a)

lemma aligned (L : ℝ) (hr : 2 ≤ r) (a : E → Bool) (T : Finset (Link h)) (e : E) :
    Aligned (graph g (ordinary g R r)) (incidence h x).adj
      (piece (incidence h x).adj T e \ fragile h x L r a T) (endpoints g)
      (continuation g R hr (from_signs g c (F ∪ R) s hub h)) x
      (largeHub g (F ∪ R) hub L) := by
  intro i hi
  obtain ⟨hi,hn⟩ := mem_sdiff.mp hi
  have ht := (mem_filter.mp hi).1
  have ha (b) : (port h x i b).1 ∈ ordinary g R r := by
    have hu : (port h x i b).1 ∉ F ∪ exceptional g R r := fun hz =>
      hn (mem_union_right _ (mem_filter.mpr ⟨ht,b,hz⟩))
    exact mem_sdiff.mpr ⟨(mem_union.mp (port_mem h x i b)).resolve_left
      (fun hh => hu (mem_union_left _ hh)),fun hh => hu (mem_union_right _ hh)⟩
  have hd (b) : Direct g (ordinary g R r) i.1 (Signs.head g (port h x i b)) (port h x i b) :=
    ⟨ha b,port_tail h x i b,rfl⟩
  have hu (b) : (graph g (ordinary g R r)).Adj i.1 (Signs.head g (port h x i b)) := by
    rw [← mem_edgeSet,← (hd b).endpoints_eq]
    exact ordinary_edge hr (ha b)
  refine ⟨_,i.1,_,(hu false).symm,hu true,?_,(hd true).endpoints_eq,
    ⟨_,_,hd false,hd true,mate_pair h x _ _⟩,hub_link h i,?_⟩
  · rw [Sym2.eq_swap]
    exact (hd false).endpoints_eq
  · exact le_of_not_gt fun hh => hn (mem_union_left _
      (mem_filter.mpr ⟨mem_univ _,mem_filter.mpr ⟨mem_univ _,Or.inl hh⟩⟩))

end LinearArboricity.Terminal.Links
