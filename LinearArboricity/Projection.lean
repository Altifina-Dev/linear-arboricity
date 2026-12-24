import LinearArboricity.Ranks

/-! A graph of copies projects bijectively on the real edges.
Vertices need not have unique preimages. -/

open Finset Real SimpleGraph
open scoped Classical

namespace LinearArboricity.Splitting
open Diffusion Potential Scale

universe u

variable {V C : Type u} [Fintype V] [Fintype C] {G H : SimpleGraph V}
    {D K : ℕ} {a : V → V → ℕ} {E : Finset (Sym2 V)}
    {x y v : V} {e : Sym2 V}

variable {F : SimpleGraph C} {ι : C → V} {X : Finset V} {n : C → ℝ} {i j : C}

def edge (ι : C → V) (i j : C) := s(ι i,ι j)

structure Projection (H : SimpleGraph V) (E : Finset (Sym2 V))
    (F : SimpleGraph C) (ι : C → V) : Prop where
  graph : ∀ i j, F.Adj i j → H.Adj (ι i) (ι j)
  belongs : ∀ i j, F.Adj i j → edge ι i j ∈ E
  covers : ∀ e ∈ E, ∃ i j, F.Adj i j ∧ edge ι i j = e
  unique : ∀ i j k l, F.Adj i j → F.Adj k l → ι i = ι k → ι j = ι l → i = k

noncomputable def atCopy (F : SimpleGraph C) (ι : C → V) (i : C) :=
  (F.neighborFinset i).image (edge ι i)

noncomputable def obstructed (F : SimpleGraph C) (ι : C → V) (X : Finset V) (i : C) :=
  ((F.neighborFinset i).filter fun j => ι j ∈ X).image (edge ι i)

noncomputable def barred (ι : C → V) (X : Finset V) := univ.filter fun i => ι i ∈ X

omit [Fintype V] [Fintype C] in
theorem Projection.inj (h : Projection H E F ι) {k : C}
    (hj : F.Adj i j) (hk : F.Adj i k) (he : edge ι i j = edge ι i k) : j = k :=
  h.unique _ _ _ _ hj.symm hk.symm
    (by rcases Sym2.eq_iff.mp he with h' | h'
        · exact h'.2
        · exact h'.2.trans h'.1) rfl

omit [Fintype V] in
theorem Projection.names (h : Projection H E F ι) :
    Names F (edge ι) (atCopy F ι) :=
  ⟨fun _ _ _ => Sym2.eq_swap,fun _ j he =>
    mem_image.mpr ⟨j,(mem_neighborFinset _ _ _).mpr he,rfl⟩,
    fun _ _ _ ha hb => h.inj ha hb⟩

omit [Fintype V] in
theorem Projection.realizes (h : Projection H E F ι) :
    Realizes F (edge ι) E (barred ι X) X :=
  ⟨ι,fun _ => by simp [barred],fun i j he => ⟨rfl,h.belongs i j he⟩,h.covers⟩

omit [Fintype V] in
theorem Projection.card (h : Projection H E F ι) (i : C) :
    (atCopy F ι i).card = F.degree i := by
  refine card_image_of_injOn ?_
  intro j hj k hk he
  exact h.inj ((mem_neighborFinset _ _ _).mp hj) ((mem_neighborFinset _ _ _).mp hk) he

omit [Fintype V] in
theorem obstructed_sub (F : SimpleGraph C) (ι : C → V) (X : Finset V) (i : C) :
    obstructed F ι X i ⊆ atCopy F ι i :=
  image_subset_image (filter_subset _ _)

end LinearArboricity.Splitting
