import LinearArboricity.RealEdge

/-! Category counts in the incidence representation agree with the
corresponding neighbor counts in the graph. -/

open Finset SimpleGraph
open scoped Classical

namespace LinearArboricity.Splitting
open Signs

universe u v
variable {V : Type u} {C : Type v} [Fintype V] [Fintype C]
    {G H : SimpleGraph V} {k d : ℕ} {x y : V} {c : C} {cat : V → V → C}

omit [Fintype V] in
theorem degree_filter {J : Type*} [Fintype J] (g : Ends J V)
    (h : ∀ e, g e false ≠ g e true) (x : V) :
    Signs.degree g univ x = (univ.filter fun e => ∃ i, g e i = x).card := by
  rw [Signs.degree,card_filter]
  apply sum_congr rfl
  intro e _
  by_cases he : g e false = x
  · have hh : g e true ≠ x := fun ht => h e (he.trans ht.symm)
    simp [he,hh,inc]
  · simp [he,inc]

omit [Fintype C] in
theorem degree_kind (G : SimpleGraph V) (cat : V → V → C) (x : V) (c : C) :
    Signs.degree (bins (endsOf G) (kind G cat)) univ (x,c) =
      ((G.neighborFinset x).filter (fun y => cat x y = c)).card := by
  rw [degree_filter _ (fun e he => (ends_adj e false).ne (congrArg Prod.fst he))]
  let A := univ.filter fun e => ∃ i, bins (endsOf G) (kind G cat) e i = (x,c)
  let Y := (G.neighborFinset x).filter (fun y => cat x y = c)
  have he : A.image Subtype.val = Y.image (fun y => s(x,y)) := by
    ext e
    constructor
    · intro he
      obtain ⟨e,ha,rfl⟩ := mem_image.mp he
      have hh : ∃ i, bins (endsOf G) (kind G cat) e i = (x,c) := (mem_filter.mp ha).2
      obtain ⟨y,hy,hc,he⟩ := (ends_kind e x cat c).mp hh
      exact mem_image.mpr ⟨y,mem_filter.mpr ⟨(mem_neighborFinset _ _ _).mpr hy,hc⟩,he⟩
    · intro he
      obtain ⟨y,hy,rfl⟩ := mem_image.mp he
      obtain ⟨hh,hc⟩ := mem_filter.mp hy
      have ha := (mem_neighborFinset _ _ _).mp hh
      let e : RealEdge G := ⟨s(x,y),mem_edgeFinset.mpr ha⟩
      exact mem_image.mpr ⟨e,mem_filter.mpr ⟨mem_univ _,(ends_kind e x cat c).mpr
        ⟨y,ha,hc,rfl⟩⟩,rfl⟩
  have hh := congrArg Finset.card he
  rw [card_image_of_injective _ Subtype.val_injective,card_image_of_injective] at hh
  · convert hh using 2
    ext e
    simp [A]
  · intro y z hyz
    rcases Sym2.eq_iff.mp hyz with h|h
    · exact h.2
    · exact h.2.trans h.1

theorem degree_graph (G : SimpleGraph V) (x : V) :
    Signs.degree (endsOf G) univ x = G.degree x := by
  simpa [Signs.degree,inc,bins,kind] using degree_kind G (fun _ _ => ()) x ()

end LinearArboricity.Splitting
