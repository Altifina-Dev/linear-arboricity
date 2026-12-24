import LinearArboricity.WaitingCircuit

/-! Symmetric differences preserve the incidence parity, and the
factors multiply. -/

open Finset
open scoped Classical

namespace LinearArboricity.Terminal.Links
open Signs

variable {V E : Type*} {g : Ends E V} {c : Ends E Bool}
    {X Y Z R : Finset E} {r : ℕ}

noncomputable def delta (X Y : Finset E) := (X \ Y) ∪ (Y \ X)

lemma split_delta (X Y : Finset E) :
    Disjoint (X \ Y) (Y \ X) :=
  disjoint_left.mpr fun _ hx hy => (mem_sdiff.mp hx).2 (mem_sdiff.mp hy).1

lemma delta_sub (hx : X ⊆ R) (hy : Y ⊆ R) : delta X Y ⊆ R :=
  union_subset ((sdiff_subset).trans hx) ((sdiff_subset).trans hy)

lemma remove_inter (X Y : Finset E) : X \ (X ∩ Y) = X \ Y := by ext; simp

lemma delta_even (hx : EvenAt g X) (hy : EvenAt g Y) : EvenAt g (delta X Y) := by
  intro v
  obtain ⟨k,hk⟩ := hx v
  obtain ⟨j,hj⟩ := hy v
  have he : degree g (X \ (X ∩ Y)) v + degree g (X ∩ Y) v = degree g X v :=
    sum_sdiff inter_subset_left
  have he' : degree g (Y \ (Y ∩ X)) v + degree g (Y ∩ X) v = degree g Y v :=
    sum_sdiff inter_subset_left
  rw [remove_inter] at he
  rw [remove_inter,inter_comm Y X] at he'
  have hu : degree g (delta X Y) v = degree g (X \ Y) v + degree g (Y \ X) v :=
    sum_union (split_delta X Y)
  exact ⟨k+j-degree g (X ∩ Y) v,by omega⟩

lemma delta_factor (c : Ends E Bool) (X Y : Finset E) :
    ∏ e ∈ delta X Y, factor c e =
      (∏ e ∈ X, factor c e) * ∏ e ∈ Y, factor c e := by
  have he := prod_sdiff (f := factor c) (show X ∩ Y ⊆ X from inter_subset_left)
  have he' := prod_sdiff (f := factor c) (show Y ∩ X ⊆ Y from inter_subset_left)
  rw [remove_inter] at he
  rw [remove_inter,inter_comm Y X] at he'
  rw [delta,prod_union (split_delta X Y),← he,← he']
  rcases factor_cases c (X ∩ Y) with h|h <;> rw [h] <;> ring

lemma Circuit.sub_eq (hx : Circuit g X) (hy : Circuit g Y) (hs : X ⊆ Y) : X = Y :=
  Subset.antisymm hs (hy.minimal X hs hx.nonempty hx.even)

lemma sdiff_nonempty (h : ¬ X ⊆ Y) : (X \ Y).Nonempty := by
  obtain ⟨e,he,hn⟩ := not_subset.mp h
  exact ⟨e,mem_sdiff.mpr ⟨he,hn⟩⟩

lemma Circuit.mixed (hy : Circuit g Y) (hz : Circuit g Z)
    (hu : (X ∩ Y).Nonempty) (hs : Z ⊆ delta X Y) :
    (X ∩ Z).Nonempty ∧ Z ≠ X ∧ Z \ X ⊆ Y \ X := by
  obtain ⟨e,he⟩ := hu
  obtain ⟨hex,hey⟩ := mem_inter.mp he
  have hn : e ∉ Z := fun he => by simpa [delta,hex,hey] using hs he
  have hsub : Z \ X ⊆ Y \ X := by
    intro f hf
    obtain ⟨hf,hh⟩ := mem_sdiff.mp hf
    exact (mem_union.mp (hs hf)).resolve_left fun h => hh (mem_sdiff.mp h).1
  refine ⟨?_,fun h => hn (h ▸ hex),hsub⟩
  by_contra hh
  have hh' : Z ⊆ Y := by
    intro f hf
    have hu : f ∉ X := fun h => hh ⟨f,mem_inter.mpr ⟨h,hf⟩⟩
    exact (mem_sdiff.mp (hsub (mem_sdiff.mpr ⟨hf,hu⟩))).1
  exact hn ((hz.sub_eq hy hh').symm ▸ hey)

end LinearArboricity.Terminal.Links
