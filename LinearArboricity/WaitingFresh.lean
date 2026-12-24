import LinearArboricity.WaitingManySigns

/-! A trace with many distinct signs in each complete block has a
window of fresh readings ending at the base or at an earlier sign. -/

open Finset
open scoped Classical

namespace LinearArboricity.Terminal.Trace

variable {F : Type*} {n l t i j k : ℕ} {f : ℕ → F}

noncomputable def seen (f : ℕ → F) (i : ℕ) := (range i).image f
noncomputable def newSigns (f : ℕ → F) (i j : ℕ) := seen f j \ seen f i
noncomputable def chunk (f : ℕ → F) (i l : ℕ) := (Ico i (i+l)).image f

lemma seen_mono (f : ℕ → F) (h : i ≤ j) : seen f i ⊆ seen f j :=
  image_subset_image (range_mono h)

lemma advance (f : ℕ → F) (i j : ℕ) :
    (newSigns f i j).card ≤ (newSigns f (i+1) j).card + 1 := by
  have hh : newSigns f i j ⊆ insert (f i) (newSigns f (i+1) j) := by
    intro v hv
    obtain ⟨hv,h⟩ := mem_sdiff.mp hv
    by_cases he : v = f i
    · exact mem_insert.mpr (.inl he)
    · refine mem_insert_of_mem (mem_sdiff.mpr ⟨hv,?_⟩)
      simpa [seen,range_add_one,he] using h
  exact (card_le_card hh).trans (card_insert_le _ _)

lemma gap (ht : 0 < t) (h : t ≤ (newSigns f i j).card) (hij : i ≤ j) :
    ∃ k, i ≤ k ∧ k < j ∧ (newSigns f k j).card = t := by
  let S := (Icc i j).filter fun k => t ≤ (newSigns f k j).card
  have hn : S.Nonempty := ⟨i,mem_filter.mpr ⟨mem_Icc.mpr ⟨le_rfl,hij⟩,h⟩⟩
  let a := S.max' hn
  obtain ⟨ha,hb⟩ := mem_filter.mp (show a ∈ S from max'_mem S hn)
  obtain ⟨ha,hc⟩ := mem_Icc.mp ha
  have hd : a < j := by
    by_contra! h'
    have he := hc.antisymm h'
    simp [newSigns,he] at hb
    omega
  have he : (newSigns f (a+1) j).card < t := by
    by_contra! h'
    have he : a+1 ≤ a := le_max' S (a+1) (mem_filter.mpr
      ⟨mem_Icc.mpr ⟨by omega,hd⟩,h'⟩)
    omega
  have := advance f a j
  exact ⟨a,ha,hd,by omega⟩

lemma chunk_le (h : ∀ a ∈ Ico j (j+l), f a ∉ seen f k) :
    (chunk f j l).card ≤ (newSigns f k j).card + (newSigns f j (j+l)).card := by
  have hs : chunk f j l ⊆ newSigns f k j ∪ newSigns f j (j+l) := by
    intro z hz
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hz
    by_cases he : f a ∈ seen f j
    · exact mem_union_left _ (mem_sdiff.mpr ⟨he,h a ha⟩)
    · exact mem_union_right _ (mem_sdiff.mpr ⟨mem_image_of_mem f
        (mem_range.mpr (mem_Ico.mp ha).2),he⟩)
  exact (card_le_card hs).trans (card_union_le _ _)

structure Window (f : ℕ → F) (n l t a b : ℕ) : Prop where
  positive : 0 < a
  order : a < b
  width : b-a ≤ 2*l
  last : b ≤ n
  fresh : t ≤ (newSigns f a b).card
  old : b = n ∨ f b ∈ seen f a

end LinearArboricity.Terminal.Trace
