import LinearArboricity.DenseIncidences

/-! Simultaneously color the edges from the exceptional vertices to the
layers. Colors reaching the same layer vertex must all be distinct. -/

open scoped Classical
open Finset

namespace LinearArboricity.Dense

universe u

variable {V : Type u} {q m : ℕ} {S : Finset V} {T I : Fin q → Finset V}
  {R : V → Finset V} {r : V → Fin q → ℕ} {a : V → V → Fin q}

structure Assigned (S : Finset V) (R : V → Finset V) (r : V → Fin q → ℕ)
    (T I : Fin q → Finset V) (a : V → V → Fin q) : Prop where
  counts : ∀ x ∈ S, ∀ i, ((R x).filter (fun y => a x y = i)).card = r x i
  safe : ∀ x ∈ S, ∀ y ∈ R x, y ∉ T (a x y) ∪ I (a x y)
  unique : ∀ x ∈ S, ∀ z ∈ S, ∀ y ∈ R x, y ∈ R z → a x y = a z y → x = z

private noncomputable def usedLabels (S : Finset V) (R : V → Finset V)
    (T I : Fin q → Finset V) (a : V → V → Fin q) (i : Fin q) : Finset V :=
  T i ∪ I i ∪ S.biUnion fun x => (R x).filter fun y => a x y = i

private lemma label_load (R : V → Finset V) (a : V → V → Fin q) (y : V)
    (hl : load T I y ≤ m) (hs : S.card ≤ m) :
    load (usedLabels S R T I a) (fun _ => ∅) y ≤ 2 * m := by
  let B := univ.filter fun i => y ∈ T i ∪ I i
  let C := S.image fun x => a x y
  have hb : B.card ≤ m := by simpa [B, load] using hl
  have hc : C.card ≤ m := card_image_le.trans hs
  have he : univ.filter (fun i => y ∈ usedLabels S R T I a i) ⊆ B ∪ C := by
    intro i hi
    rcases mem_union.mp (mem_filter.mp hi).2 with h | h
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _, h⟩)
    · obtain ⟨x, hx, hxy⟩ := mem_biUnion.mp h
      exact mem_union_right _ (mem_image.mpr ⟨x, hx, (mem_filter.mp hxy).2⟩)
  have := (card_le_card he).trans (card_union_le _ _)
  simp only [load, union_empty, sum_boole, Nat.cast_id]
  omega

theorem assign_all (hq : 0 < q) (hs : S.card ≤ m)
    (ht : ∀ i, (T i ∪ I i).card ≤ m)
    (hl : ∀ x ∈ S, ∀ y ∈ R x, load T I y ≤ m)
    (hr : ∀ x ∈ S, ∑ i, r x i = (R x).card)
    (hc : ∀ x ∈ S, ∀ i, r x i ≤ 2)
    (hbig : ∀ x ∈ S, 7 * m < (R x).card) :
    ∃ a : V → V → Fin q, Assigned S R r T I a := by
  induction S using Finset.induction_on with
  | empty => exact ⟨fun _ _ => ⟨0, hq⟩, by constructor <;> simp⟩
  | @insert x S hx ih =>
    have hsub : S ⊆ insert x S := subset_insert _ _
    have hs' := (card_le_card hsub).trans hs
    have hxin := mem_insert_self x S
    obtain ⟨a, ha⟩ := ih hs' (fun y hy => hl y (hsub hy)) (fun y hy => hr y (hsub hy))
      (fun y hy => hc y (hsub hy)) (fun y hy => hbig y (hsub hy))
    have hrow (i) : (usedLabels S R T I a i).card ≤ 3 * m := by
      apply (card_union_le _ _).trans
      have hh := card_biUnion_le_card_mul S (fun z => (R z).filter fun y => a z y = i) 2
        (fun z hz => (ha.counts z hz i).trans_le (hc _ (hsub hz) i))
      have := ht i
      omega
    obtain ⟨f, hf, hfree⟩ := assign_incidences (r x) (usedLabels S R T I a)
      hq (hr x hxin) (hc x hxin) (hbig x hxin) hrow
      (fun y hy => label_load R a y (hl x hxin y hy) hs')
    let b := fun z => if z = x then f else a z
    have bx : b x = f := by simp [b]
    have bz (z) (hz : z ∈ S) : b z = a z :=
      if_neg (show z ≠ x from fun he => hx (he ▸ hz))
    have hne (z) (hz : z ∈ S) (y) (hy : y ∈ R x) (hy' : y ∈ R z) :
        b x y ≠ b z y := by
      rw [bx, bz z hz]
      intro he
      exact hfree y hy (mem_union_right _ (mem_biUnion.mpr
        ⟨z, hz, mem_filter.mpr ⟨hy', he.symm⟩⟩))
    refine ⟨b, ?_, ?_, ?_⟩
    · intro z hz i
      rcases mem_insert.mp hz with rfl | hz
      · rw [bx]
        exact hf i
      · rw [bz z hz]
        exact ha.counts z hz i
    · intro z hz y hy
      rcases mem_insert.mp hz with rfl | hz
      · rw [bx]
        exact fun h => hfree y hy (mem_union_left _ h)
      · rw [bz z hz]
        exact ha.safe z hz y hy
    · intro z hz w hw y hy hy' he
      rcases mem_insert.mp hz with rfl | hzS <;> rcases mem_insert.mp hw with rfl | hwS
      · rfl
      · exact False.elim (hne w hwS y hy hy' he)
      · exact False.elim (hne z hzS y hy' hy he.symm)
      · rw [bz z hzS, bz w hwS] at he
        exact ha.unique z hzS w hwS y hy hy' he

end LinearArboricity.Dense
