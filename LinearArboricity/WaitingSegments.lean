import LinearArboricity.WaitingPassageCount

/-! Divide a long eligible path into full segments of length h and
find a segment containing many ordinary edges. -/

open Finset
open scoped Classical

namespace LinearArboricity.Terminal

variable {F I V : Type*} {n h b c m : ℕ}

noncomputable def exceptional (n : ℕ) (ordinary : ℕ → Prop) (frag : ℕ → F) (f : F) :=
  (range n).filter fun i => ¬ ordinary i ∧ frag i = f

noncomputable def block (ordinary : ℕ → Prop) (h j : ℕ) :=
  (range h).filter fun i => ordinary (j*h+i)

lemma dense_block (frag : ℕ → F) (ordinary : ℕ → Prop)
    (hh : 0 < h) (hl : 100*h ≤ n) (hb : 100*(m*b) ≤ n)
    (hf : ((range n).image frag).card ≤ m)
    (he : ∀ f, (exceptional n ordinary frag f).card ≤ b) :
    ∃ j ∈ range (n/h), h ≤ 2*(block ordinary h j).card := by
  let S := (range n).image frag
  let T := range (n/h)
  let A (j : ℕ) := (block ordinary h j).image (fun i => j*h+i)
  have hc : range (n/h*h) ⊆ S.biUnion (exceptional n ordinary frag) ∪ T.biUnion A := by
    intro i hi
    have hu := mem_range.mp hi
    have hv := Nat.div_mul_le_self n h
    by_cases h' : ordinary i
    · have hq : i/h < n/h := (Nat.div_lt_iff_lt_mul hh).mpr hu
      have hr : i/h*h+i%h = i := by rw [Nat.mul_comm,Nat.div_add_mod]
      refine mem_union_right _ (mem_biUnion.mpr ⟨i/h,mem_range.mpr hq,
        mem_image.mpr ⟨i%h,mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt i hh),?_⟩,hr⟩⟩)
      rwa [hr]
    · have hx : i ∈ range n := mem_range.mpr (hu.trans_le hv)
      exact mem_union_left _ (mem_biUnion.mpr ⟨frag i,mem_image_of_mem frag hx,
        mem_filter.mpr ⟨hx,h',rfl⟩⟩)
  have hs : (S.biUnion (exceptional n ordinary frag)).card ≤ m*b := by
    refine card_biUnion_le.trans ((sum_le_sum (s := S) (fun f _ => he f)).trans ?_)
    rw [sum_const,smul_eq_mul]
    exact Nat.mul_le_mul_right _ hf
  by_contra! h'
  have ht : 2*(T.biUnion A).card ≤ n/h*h := by
    refine (Nat.mul_le_mul_left 2 card_biUnion_le).trans ?_
    rw [mul_sum]
    have hu (j) (hj : j ∈ T) : 2*(A j).card ≤ h :=
      (Nat.mul_le_mul_left 2 card_image_le).trans (h' j hj).le
    simpa [T] using sum_le_sum hu
  have hc' := (card_le_card hc).trans (card_union_le _ _)
  rw [card_range] at hc'
  have hx : n/h*h+n%h = n := by rw [Nat.mul_comm,Nat.div_add_mod]
  have hy := Nat.mod_lt n hh
  omega

noncomputable def segmentEdges (ordinary : ℕ → Prop) (raw : ℕ → Sym2 V) (h j : ℕ) :=
  (block ordinary h j).image fun i => raw (j*h+i)

lemma segment_card (ordinary : ℕ → Prop) (raw : ℕ → Sym2 V) {j : ℕ}
    (hj : j ∈ range (n/h))
    (hr : ∀ i < n, ∀ k < n, ordinary i → ordinary k → raw i = raw k → i = k) :
    (segmentEdges ordinary raw h j).card = (block ordinary h j).card := by
  have ht := (Nat.mul_le_mul_right h (mem_range.mp hj)).trans (Nat.div_mul_le_self n h)
  rw [Nat.succ_mul] at ht
  apply card_image_of_injOn
  intro i hi k hk he
  obtain ⟨hi,hi'⟩ := mem_filter.mp hi
  obtain ⟨hk,hk'⟩ := mem_filter.mp hk
  rw [mem_range] at hi hk
  exact Nat.add_left_cancel (hr _ (by omega) _ (by omega) hi' hk' he)

end LinearArboricity.Terminal
