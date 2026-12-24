import LinearArboricity.Channel

/-! A directed incidence table satisfies the hypotheses of the
simultaneous choice lemma. -/

open Finset
open scoped Classical

namespace LinearArboricity.Channel
open Fragments Balance Splitting Signs

universe u

variable {V J I U C : Type u} [Fintype V] [Fintype J] [Fintype I] [Fintype U]
    [Fintype C]

variable (l : Labels U J I V) (a : I → Bool → Sym2 V → V × C)
    {A : I → Finset (Sym2 V)} {f : I → Sym2 V → ℝ}

omit [Fintype I] [Fintype J] [Fintype V] [Fintype C] in
theorem panel (h : ∀ i e, 0 ≤ f i e ∧ f i e ≤ 1) (A : I → Finset (Sym2 V)) :
    Panel (pile l) (pos l a false) (pos l a true) collect group hub (values A f) := by
  refine ⟨distinct l,?_,?_,?_,?_,?_,?_,?_⟩
  · intro j i v e he
    obtain ⟨z,rfl,rfl,rfl,rfl⟩ := (in_pile _).mp he
    exact ⟨!l.dir z,by rw [pos_hub]; rfl⟩
  · intro j i v e he
    obtain ⟨z,rfl,rfl,rfl,rfl⟩ := (in_pile _).mp he
    exact pos_group l a _ _
  · intro j i
    refine ⟨univ.image (atHub (V := V) C j i),card_image_le.trans (by simp),?_⟩
    intro v e he
    obtain ⟨z,rfl,rfl,rfl,rfl⟩ := (in_pile _).mp he
    exact ⟨!l.dir z,by rw [pos_hub]; exact mem_image_of_mem _ (mem_univ _)⟩
  · intro i v
    refine ⟨univ.image (atTag C J v i),card_image_le.trans (by simp),?_⟩
    intro j e he
    obtain ⟨z,rfl,rfl,rfl,rfl⟩ := (in_pile _).mp he
    exact ⟨l.dir z,by rw [pos_tag]; exact mem_image_of_mem _ (mem_univ _)⟩
  · intro j i v e he
    obtain ⟨z,rfl,rfl,rfl,rfl⟩ := (in_pile _).mp he
    rfl
  · rintro (⟨i,e⟩|z)
    · change 0 ≤ masked (A i) (f i) e ∧ masked (A i) (f i) e ≤ 1
      unfold masked
      split
      · exact h _ _
      · norm_num
    · change 0 ≤ (1:ℝ)/2 ∧ (1:ℝ)/2 ≤ 1
      norm_num
  · intro e
    exact (pos_group l a e false).trans (pos_group l a e true).symm

end LinearArboricity.Channel
