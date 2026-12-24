import LinearArboricity.CutTransferKit

/-! All prescribed ends of the connection paths are distinct. -/

open Finset Equiv
open scoped Classical

namespace LinearArboricity.Cut.Router

open Zones Quad

variable {U : Type*} {E : U → U → Prop} {ζ t : ℝ} {T : Zone ζ → Finset U} {k : ℕ}

theorem sigma_injective {n : Fin k → ℕ} (a : ∀ i, Fin (n i) → U) (B : Fin k → Finset U)
    (hx : ∀ i, Function.Injective (a i)) (hs : ∀ i j, a i j ∈ B i)
    (hd : ∀ i j, i ≠ j → Disjoint (B i) (B j)) :
    Function.Injective (fun p : Σ i, Fin (n i) ↦ a p.1 p.2) := by
  rintro ⟨i,u⟩ ⟨j,v⟩ he
  change a i u = a j v at he
  have hh : i = j := by
    by_contra hn
    exact disjoint_left.mp (hd i j hn) (hs i u) (he.symm ▸ hs j v)
  subst j
  rw [hx i he]

theorem sum_injective {X Y : Type*} (f : X ⊕ Y → U) {A B : Finset U}
    (hi : Function.Injective (fun x ↦ f (.inl x))) (hj : Function.Injective (fun y ↦ f (.inr y)))
    (ha : ∀ x, f (.inl x) ∈ A) (hb : ∀ y, f (.inr y) ∈ B) (hd : Disjoint A B) :
    Function.Injective f := by
  rintro (x|x) (y|y) he
  · exact congrArg Sum.inl (hi he)
  · exact False.elim (disjoint_left.mp hd (ha x) (he.symm ▸ hb y))
  · exact False.elim (disjoint_left.mp hd (ha y) (he ▸ hb x))
  · exact congrArg Sum.inr (hj he)

namespace Kit

variable (d : Kit E T k)

theorem endpoints [Fintype U] (a : Zones E ζ t T) :
    Ends (ends T) d.source d.dest := by
  have hi : Function.Injective d.source :=
    sum_injective d.source (fun _ _ h ↦ d.start.injective (Subtype.ext h))
      (sigma_injective d.output d.boxes (fun i ↦ (d.cell i).separate)
        (fun i ↦ (d.cell i).within) d.sep)
      (fun j ↦ (d.start j).property) (fun p ↦ (d.cell p.1).right p.2)
      (a.sep (.inr (.inr 0)) (.inr (.inl 1)) (by simp))
  have hj : Function.Injective d.port :=
    sum_injective d.port (fun _ _ h ↦ d.stop.injective (Subtype.ext h))
      (sigma_injective d.input d.boxes d.input_inj
        (fun i _ ↦ (d.cell i).inside _) d.sep)
      (fun j ↦ (d.stop j).property) (fun p ↦ (d.cell p.1).left _)
      (a.sep (.inr (.inr 1)) (.inr (.inl 0)) (by simp))
  have ha (i : d.Idx) : d.source i ∈ entry T ∪ right T := by
    rcases i with j | ⟨i,j⟩
    · exact mem_union_left _ (d.start j).property
    · exact mem_union_right _ ((d.cell i).right j)
  have hb (i : d.Idx) : d.dest i ∈ exit T ∪ left T := by
    unfold dest
    rcases wire d.two i with j | ⟨i,j⟩
    · exact mem_union_left _ (d.stop j).property
    · exact mem_union_right _ ((d.cell i).left _)
  have hd : Disjoint (entry T ∪ right T) (exit T ∪ left T) := by
    rw [disjoint_union_left,disjoint_union_right,disjoint_union_right]
    unfold entry exit right left
    exact ⟨⟨a.sep _ _ (by simp), a.sep _ _ (by simp)⟩,
      ⟨a.sep _ _ (by simp), a.sep _ _ (by simp)⟩⟩
  have hh (i : Outer) : T (.inr i) ⊆ ends T :=
    fun _ hu ↦ mem_biUnion.mpr ⟨i,mem_univ _,hu⟩
  exact ⟨hi,hj.comp (wire_inj d.two),fun i j he ↦ disjoint_left.mp hd (ha i) (he.symm ▸ hb j),
    fun i ↦ union_subset (hh (.inr 0)) (hh (.inl 1)) (ha i),
    fun i ↦ union_subset (hh (.inr 1)) (hh (.inl 0)) (hb i)⟩

theorem starting : entry T ⊆ univ.image d.source := by
  intro u hu
  obtain ⟨i,hi⟩ := d.start.surjective ⟨u,hu⟩
  exact mem_image.mpr ⟨.inl i,mem_univ _,congrArg Subtype.val hi⟩

theorem finishing : exit T ⊆ univ.image d.dest := by
  intro u hu
  obtain ⟨i,hi⟩ := d.stop.surjective ⟨u,hu⟩
  obtain ⟨j,hj⟩ := wire_onto d.two (.inl i)
  exact mem_image.mpr ⟨j,mem_univ _,(congrArg d.port hj).trans (congrArg Subtype.val hi)⟩

end Kit
end LinearArboricity.Cut.Router
