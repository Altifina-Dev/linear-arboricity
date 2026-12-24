import LinearArboricity.ChannelLevel

/-! A socket and its old edge cannot coexist. Their common name can
therefore index a single arc. The new endpoint lies in a second set
of nodes, one per class. -/

open Finset
open scoped Classical

namespace LinearArboricity.Sockets.Line
open Channel Balance Splitting Signs

universe u

variable {V J I U C : Type u} [Fintype V] [Fintype J] [Fintype I] [Fintype U]
    [Fintype C]

variable (l : Labels U J I V) (a : I → Bool → Sym2 V → (V ⊕ Sym2 V) × C)
    {A : I → Finset (Sym2 V)} {f : I → Sym2 V → ℝ}

open Fragments

def pos (b : Bool) : Arc V I U → Node (V ⊕ Sym2 V) J I C
  | .inl (i,e) => (i,.inl ((a i b e).1,b,some (a i b e).2))
  | .inr z =>
    if l.dir z = b then atTag C J (.inl (l.vtx z)) (l.grp z) b
    else atHub C (l.col z) (l.grp z) (l.half z)

def port (b : Bool) := collect ∘ pos l a b

omit [Fintype I] [Fintype J] [Fintype V] [Fintype C] [Fintype U] in
theorem pos_group (e : Arc V I U) (b : Bool) :
    group (port l a b e) = Sum.elim Prod.fst l.grp e := by
  rcases e with ⟨i,e⟩|z
  · rfl
  · simp only [port,Function.comp_apply,pos]
    split <;> rfl

omit [Fintype I] [Fintype J] [Fintype V] [Fintype C] [Fintype U] in
theorem pos_hub (z : U) :
    ends (pos l a false) (pos l a true) (.inr z) (!l.dir z) =
    atHub C (l.col z) (l.grp z) (l.half z) := by
  cases hd : l.dir z <;> simp [ends,pos,hd]

omit [Fintype I] [Fintype J] [Fintype V] [Fintype C] [Fintype U] in
theorem pos_tag (z : U) :
    ends (pos l a false) (pos l a true) (.inr z) (l.dir z) =
    atTag C J (.inl (l.vtx z)) (l.grp z) (l.dir z) := by
  cases hd : l.dir z <;> simp [ends,pos,hd]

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
    refine ⟨univ.image (atHub (V := V ⊕ Sym2 V) C j i),card_image_le.trans (by simp),?_⟩
    intro v e he
    obtain ⟨z,rfl,rfl,rfl,rfl⟩ := (in_pile _).mp he
    exact ⟨!l.dir z,by rw [pos_hub]; exact mem_image_of_mem _ (mem_univ _)⟩
  · intro i v
    refine ⟨univ.image (atTag C J (.inl v) i),card_image_le.trans (by simp),?_⟩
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


end LinearArboricity.Sockets.Line
