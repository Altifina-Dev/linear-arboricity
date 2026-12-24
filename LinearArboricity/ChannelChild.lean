import LinearArboricity.ChannelCount

/-! A split changes just the group field of each tag. The new group
index includes the chosen bit, so the relation between the two
levels is literal membership in the corresponding piece. -/

open Finset
open scoped Classical

namespace LinearArboricity.Channel
open Balance Splitting Signs

universe u

variable {V J I U C : Type u} [Fintype V] [Fintype J] [Fintype I] [Fintype U]
    [Fintype C]

variable (l : Labels U J I V) (a : I → Bool → Sym2 V → V × C)
    {A : I → Finset (Sym2 V)} {f : I → Sym2 V → ℝ}

variable {l a} {z : Arc V I U → ℤ} {B : Node V J I C → ℤ}

variable (l) (w : U → Bool)

def Labels.branch : Labels U J (I × Bool) V :=
  ⟨l.col, fun x => (l.grp x,w x),l.vtx,l.dir,l.side⟩

omit [Fintype I] [Fintype J] [Fintype V] in
theorem branch_stripe (i : I) (v : V) (b d : Bool) :
    stripe (l.branch w) (i,d) v b = piece (stripe l i v b) w d := by
  ext x
  simp [stripe,Labels.branch,piece]
  tauto

omit [Fintype I] [Fintype J] [Fintype V] in
theorem pile_size (j : J) (i : I) (v : V) :
    (pile l j i v).card =
      (univ.filter fun z => l.col z = j ∧ l.grp z = i ∧ l.vtx z = v).card :=
  card_image_of_injective _ Sum.inr_injective

omit [Fintype I] [Fintype J] [Fintype V] in
theorem branch_pile (j : J) (i : I) (v : V) (d : Bool) :
    (pile (l.branch w) j (i,d) v).card =
      ((univ.filter fun z => l.col z = j ∧ l.grp z = i ∧ l.vtx z = v ∧ w z = d)).card := by
  rw [pile_size]
  congr 1
  ext x
  simp [Labels.branch]
  tauto

open Fragments TagTest

theorem all_tags (x : U) : Sum.inr x ∈ tags (pile l) := by
  exact mem_tags.mpr ⟨_,_,_,(in_pile _).mpr ⟨x,rfl,rfl,rfl,rfl⟩⟩

theorem branch_child {W : Type u} (name : Arc V I U → W) (bit : Arc V I U → Bool)
    (x : W → Bool) (hz : ∀ e ∈ tags (pile l), z e = 1 ↔ x (name e) = bit e)
    (j : J) (i : I) (v : V) (d : Bool) :
    (pile (l.branch (mark z)) j (i,d) v).card = child (pile l) name bit x j i v d := by
  have he (y : U) : mark z y = readBit name bit x (.inr y) := by
    apply Bool.eq_iff_iff.mpr
    simpa [mark,readBit] using hz _ (all_tags l y)
  rw [branch_pile,child,pile,filter_image,card_image_of_injective _ Sum.inr_injective]
  congr 1
  ext y
  simp [he,and_assoc]

end LinearArboricity.Channel
