import LinearArboricity.LoopDefect

/-! Components of the incidence multigraph are determined by closure
of sets of vertices. The same definition handles all free leaves
already identified at one unconstrained vertex. -/

open Finset
open scoped Classical

namespace LinearArboricity.Signs

universe u v
variable {E : Type u} {V : Type v} [Fintype V] {S T D : Finset E}
    {x y : V} {e f : E} {i j : Bool}
    {g : Ends E V} {c : Ends E Bool}

def Incident (g : Ends E V) (T : Finset E) (x : V) :=
  ∃ e ∈ T, ∃ i, g e i = x

structure Component (g : Ends E V) (S T : Finset E) : Prop where
  inside : T ⊆ S
  nonempty : T.Nonempty
  closed : ∀ x, Incident g T x → ∀ e ∈ S, ∀ b, g e b = x → e ∈ T
  reaches : ∀ x, Incident g T x → ConnectedAt g T x

noncomputable def components (g : Ends E V) (S : Finset E) :=
  S.powerset.filter (Component g S)

omit [Fintype V] in
theorem mem_components : T ∈ components g S ↔ Component g S T :=
  ⟨fun h => (mem_filter.mp h).2,
    fun h => mem_filter.mpr ⟨mem_powerset.mpr h.inside,h⟩⟩

omit [Fintype V] in
theorem Component.even (h : Component g S T) (he : EvenAt g S) : EvenAt g T := by
  intro v
  by_cases hv : Incident g T v
  · have hh : degree g T v = degree g S v := by
      exact sum_subset h.inside fun e he hh => by
        have hn (i) : g e i ≠ v := fun h' => hh (h.closed v hv e he i h')
        simp [inc,hn]
    rw [hh]
    exact he v
  · refine ⟨0,?_⟩
    rw [mul_zero]
    exact sum_eq_zero fun e he => by
      have hn (i) : g e i ≠ v := fun h' => hv ⟨e,he,i,h'⟩
      simp [inc,hn]

theorem Component.sub (h : Component g S T) (h' : Component g S D)
    (ht : Incident g T x) (hd : Incident g D x) : T ⊆ D := by
  let W := univ.filter (Incident g D)
  have hc : ∀ e ∈ T, ∀ b, g e b ∈ W → g e (!b) ∈ W := by
    intro e he b hb
    exact mem_filter.mpr ⟨mem_univ _,e,h'.closed _ (mem_filter.mp hb).2 e
      (h.inside he) b rfl,!b,rfl⟩
  have hh := h.reaches x ht W (mem_filter.mpr ⟨mem_univ _,hd⟩) hc
  exact fun e he => h'.closed _ (mem_filter.mp (hh e he false)).2 e (h.inside he) false rfl

theorem Component.unique (h : Component g S T) (h' : Component g S D)
    (ht : Incident g T x) (hd : Incident g D x) : T = D :=
  Subset.antisymm (h.sub h' ht hd) (h'.sub h hd ht)

def ClosedSet (g : Ends E V) (S : Finset E) (U : Finset V) :=
  ∀ e ∈ S, ∀ b, g e b ∈ U → g e (!b) ∈ U

noncomputable def zone (g : Ends E V) (S : Finset E) (x : V) :=
  univ.filter (fun y => ∀ U, ClosedSet g S U → x ∈ U → y ∈ U)

theorem zone_closed (g : Ends E V) (S : Finset E) (x : V) : ClosedSet g S (zone g S x) := by
  intro e he b hb
  exact mem_filter.mpr ⟨mem_univ _,fun U hu hx =>
    hu _ he b ((mem_filter.mp hb).2 U hu hx)⟩

theorem ClosedSet.compl {U : Finset V} (h : ClosedSet g S U) :
    ClosedSet g S Uᶜ := by
  intro e he b hb
  refine mem_compl.mpr (fun hh => mem_compl.mp hb ?_)
  simpa only [Bool.not_not] using h e he (!b) hh

theorem mem_zone (g : Ends E V) (S : Finset E) (x : V) : x ∈ zone g S x :=
  mem_filter.mpr ⟨mem_univ _,fun _ _ h => h⟩

theorem has_component (g : Ends E V) (he : e ∈ S) :
    ∃ T ∈ components g S, e ∈ T := by
  let x := g e false
  let Z := zone g S x
  let T := S.filter fun f => g f false ∈ Z
  have ht : T ⊆ S := filter_subset _ _
  have hx : e ∈ T := mem_filter.mpr ⟨he,mem_zone g S x⟩
  have hh (f : E) (hf : f ∈ S) (b : Bool) : f ∈ T ↔ g f b ∈ Z := by
    cases b
    · simp [T,hf]
    · refine ⟨fun h => zone_closed g S x f hf false (mem_filter.mp h).2,
        fun h => mem_filter.mpr ⟨hf,zone_closed g S x f hf true h⟩⟩
  have hi {v : V} (hv : Incident g T v) : v ∈ Z := by
    obtain ⟨f,hf,b,rfl⟩ := hv
    exact (hh f (ht hf) b).mp hf
  refine ⟨T,mem_components.mpr ⟨ht,⟨e,hx⟩,?_,?_⟩,hx⟩
  · intro y hy f hf b hb
    exact (hh f hf b).mpr (hb.symm ▸ hi hy)
  · intro y hy U hyU hc f hf b
    have hc' : ClosedSet g S (U ∩ Z) := by
      intro f hf b hb
      obtain ⟨hb,hz⟩ := mem_inter.mp hb
      exact mem_inter.mpr ⟨hc f ((hh f hf b).mpr hz) b hb,zone_closed g S x _ hf b hz⟩
    have hxU : x ∈ U ∩ Z := by
      by_contra hv
      have hy' := (mem_filter.mp (hi hy)).2 _ hc'.compl (mem_compl.mpr hv)
      exact mem_compl.mp hy' (mem_inter.mpr ⟨hyU,hi hy⟩)
    have hz := (hh f (ht hf) b).mp hf
    exact (mem_inter.mp ((mem_filter.mp hz).2 _ hc' hxU)).1

end LinearArboricity.Signs
