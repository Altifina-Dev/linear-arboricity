import LinearArboricity.HeavyComponent
import LinearArboricity.WaitingTrails
import LinearArboricity.CleanWindow

/-! One simultaneous transfer hits every component with a sufficiently
large disjoint set of eligible edges. Other components will use hubs. -/

open Finset SimpleGraph Real
open scoped Classical

namespace LinearArboricity.Separation
open Transfer Protect

variable {V I J : Type*} [Fintype V] [Fintype I] [Fintype J]
    {d K : ℕ} {G M H : SimpleGraph V} {P : Finset (Sym2 V)}
    {A : I → Finset (Sym2 V)} {μ : J → V → ℝ} {R : J → ℝ} {X Y : Finset V}

noncomputable def eligible_part (P U : Finset (Sym2 V)) :=
  univ.filter fun e : ↥P => e.val ∈ U

omit [Fintype V] in
theorem part_count {U : Finset (Sym2 V)} (hu : U ⊆ P) :
    (eligible_part P U).card = U.card := by
  have he : (eligible_part P U).image Subtype.val = U := by
    ext e
    constructor
    · intro he
      obtain ⟨i,hi,rfl⟩ := mem_image.mp he
      exact (mem_filter.mp hi).2
    · intro he
      exact mem_image.mpr ⟨⟨e,hu he⟩,mem_filter.mpr ⟨mem_univ _,he⟩,rfl⟩
  have hh := congrArg Finset.card he
  rwa [card_image_of_injective _ Subtype.val_injective] at hh

theorem hit_components (hd : Large K d) (r : Transfer.Receiver G H M X)
    (h : Eligible G M P d) (hm : Measures μ R K d)
    (ha : ∀ i, A i ⊆ P) (hl : ∀ i, (d ^ r0)^12 ≤ (A i).card)
    (hs : ∀ i j e, e ∈ A i → e ∈ A j → i = j) :
    ∃ B : Finset ↥P, Transfer.Receiver G (enlarge H M B) (remain M B) (X ∪ blocked M B) ∧
      Disjoint X (blocked M B) ∧ (∀ j, ∑ v ∈ blocked M B, μ j v ≤ 2/log d^3 * R j) ∧
      (∀ i, ∃ e ∈ B, e.val ∈ A i) ∧
      (∀ v, (moved B).degree v ≤ 1) ∧ (∀ v, degIn G (blocked M B) v ≤ 4) ∧
      Recent G (blocked M B) 1 := by
  choose L sub len using fun i => exists_subset_card_eq (hl i)
  let T (i : I) := eligible_part P (L i)
  have he (i : I) : ((T i).card : ℝ) = scale d ^ 12 := by
    unfold T
    rw [part_count ((sub i).trans (ha i)),len i]
    simp only [scale,Nat.cast_pow]
  have ht : Trails T K d := by
    refine ⟨?_,fun i => (he i).le,?_⟩
    · intro i
      rw [he]
      have hp := hd.d_le
      have hh := hd.one
      linarith only [pow_nonneg (show 0 ≤ scale d by linarith) 12]
    · intro e
      apply le_trans _ (one_le_pow₀ (show 1 ≤ d from (by have := hd.cover.degree; omega)))
      refine card_le_one.mpr ?_
      intro i hi j hj
      exact hs i j _ (sub i (mem_filter.mp (mem_filter.mp hi).2).2)
        (sub j (mem_filter.mp (mem_filter.mp hj).2).2)
  obtain ⟨_,B,_,a,hb,hh,hμ,hb'⟩ := exists_transfer hd r h (ht.tests hd) hm
  have hm' : M ≤ G := le_sup_right.trans r.sub
  refine ⟨B,hb,hh,hμ,?_,a.moved_degree h,a.neighbors h hm' le_rfl,
    fun x => a.ball (by decide) h hm' x⟩
  intro i
  obtain ⟨e,he,hp⟩ := hb' i
  exact ⟨e,he,sub i (mem_filter.mp (positive_test hp)).2⟩

end LinearArboricity.Separation
