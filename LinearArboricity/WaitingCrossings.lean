import LinearArboricity.WaitingPacking

/-! Any connected unmarked fragment meets at most two packed blocks.
The other links lie in the short components attached to these blocks. -/

open Finset
open scoped Classical

namespace LinearArboricity.Terminal.Links
open Signs

variable {V E : Type*} [Fintype V] {g : Ends E V} {A S R F T X Y : Finset E}
    {s : ℕ} {u v w : V} {e f : E} {C : Finset (Finset E)}

noncomputable def touches (C : Finset (Finset E)) (X : Finset E) :=
  C.filter fun Y => (Y ∩ X).Nonempty

lemma Packing.touch_count (p : Packing g S A s C) (hd : ∀ v, degree g S v ≤ 2)
    (hx : X ⊆ S) (hc : ConnectedAt g X v) (hn : ∀ Y ∈ C, ¬Y ⊆ X) :
    (touches C X).card ≤ 2 := by
  let D := touches C X
  have he (Y : ↥D) : ∃ e ∈ Y.val, e ∈ border g X S := by
    obtain ⟨hy,hu⟩ := mem_filter.mp Y.property
    obtain ⟨_,hr⟩ := p.rooted _ hy
    exact crosses hr (p.inside _ hy) hu (hn _ hy)
  choose f hf hg using he
  rw [← card_attach]
  refine le_trans (card_le_card_of_injOn f (fun Y _ => hg Y) ?_)
    (border_bound hd hx hc)
  intro Y _ Z _ he
  exact Subtype.ext (p.unique Y.val (mem_filter.mp Y.property).1 Z.val
    (mem_filter.mp Z.property).1 _ (hf Y) (he.symm ▸ hf Z))

omit [Fintype V] in
lemma adjacent_piece (h : e ∈ piece g X v) {a b : Bool} (he : g e a = g f b)
    (hf : f ∈ X) : f ∈ piece g X v := by
  obtain ⟨hx,hj⟩ := mem_filter.mp h
  have hu : joined g X v (g f b) := he ▸ hj.trans (joined_edge hx false a)
  exact mem_filter.mpr ⟨hf,hu.trans (joined_edge hf b false)⟩

noncomputable def outside (C : Finset (Finset E)) (X : Finset E) :=
  X \ C.biUnion id

lemma reach_border (hx : X ⊆ S) (hc : ConnectedAt g X v)
    (ht : (touches C X).Nonempty)
    (hu : e ∈ outside C X) :
    ∃ B ∈ touches C X, ∃ d ∈ border g B S, e ∈ piece g (outside C X) (g d false) := by
  let U := outside C X
  let Q := piece g U (g e false)
  have he : e ∈ Q := piece_mem hu false
  have hq : Q ⊆ U := filter_subset _ _
  have hn : ¬ X ⊆ Q := by
    intro hn
    obtain ⟨B,hb⟩ := ht
    obtain ⟨hb,f,hf⟩ := mem_filter.mp hb
    exact (mem_sdiff.mp (hq (hn (mem_inter.mp hf).2))).2
      (mem_biUnion.mpr ⟨B,hb,(mem_inter.mp hf).1⟩)
  obtain ⟨f,hf,ho⟩ := crosses hc hx ⟨e,mem_inter.mpr ⟨(mem_sdiff.mp hu).1,he⟩⟩ hn
  obtain ⟨ho,b,hb⟩ := mem_filter.mp ho
  obtain ⟨⟨d,a⟩,hd,hda⟩ := mem_image.mp hb
  have hd := (mem_product.mp hd).1
  change d ∈ Q at hd
  change g d a = g f b at hda
  have hf' : f ∈ C.biUnion id := by
    by_contra hf'
    exact (mem_sdiff.mp ho).2 (adjacent_piece hd hda (mem_sdiff.mpr ⟨hf,hf'⟩))
  obtain ⟨B,hB,hb⟩ := mem_biUnion.mp hf'
  refine ⟨B,mem_filter.mpr ⟨hB,f,mem_inter.mpr ⟨hb,hf⟩⟩,d,?_,?_⟩
  · obtain ⟨hh,ht⟩ := mem_sdiff.mp (hq hd)
    exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨hx hh,fun h => ht (mem_biUnion.mpr ⟨B,hB,h⟩)⟩,
      a,hda.symm ▸ node (g := g) hb b⟩
  · have hh := (mem_filter.mp hd).2.piece_eq
    exact hh ▸ he

omit [Fintype V] in
lemma Packing.short_piece (p : Packing g S A s C) (hx : X ⊆ S) (u : V) :
    (piece g (outside C X) u ∩ A).card < s := by
  refine p.short _ ((filter_subset _ _).trans (sdiff_subset.trans hx)) ?_ u
    (piece_connected g _ _)
  exact disjoint_left.mpr fun _ h h' => (mem_sdiff.mp (mem_filter.mp h).1).2 h'

lemma Packing.small (p : Packing g S A s C) (hd : ∀ v, degree g S v ≤ 2)
    (hx : X ⊆ S) (hc : ConnectedAt g X v) (hn : ∀ Y ∈ C, ¬Y ⊆ X) :
    (X ∩ A).card ≤ 6*s := by
  let D := touches C X
  have hh : D.card ≤ 2 := p.touch_count hd hx hc hn
  by_cases ht : D.Nonempty
  · let Q e := piece g (outside C X) (g e false) ∩ A
    let N (B : Finset E) := (B ∩ A) ∪ (border g B S).biUnion Q
    have hu : X ∩ A ⊆ D.biUnion N := by
      intro e he
      obtain ⟨he,ha⟩ := mem_inter.mp he
      by_cases h : e ∈ C.biUnion id
      · obtain ⟨B,hb,hb'⟩ := mem_biUnion.mp h
        exact mem_biUnion.mpr ⟨B,mem_filter.mpr ⟨hb,e,mem_inter.mpr ⟨hb',he⟩⟩,
          mem_union_left _ (mem_inter.mpr ⟨hb',ha⟩)⟩
      · obtain ⟨B,hb,d,hd,hu⟩ := reach_border hx hc ht (mem_sdiff.mpr ⟨he,h⟩)
        exact mem_biUnion.mpr ⟨B,hb,mem_union_right _
          (mem_biUnion.mpr ⟨d,hd,mem_inter.mpr ⟨hu,ha⟩⟩)⟩
    have hb (B) (hB : B ∈ D) : (N B).card ≤ s+2*s := by
      have hh := (mem_filter.mp hB).1
      obtain ⟨u,hu⟩ := p.rooted _ hh
      refine (card_union_le _ _).trans (Nat.add_le_add (p.size _ hh).le (card_biUnion_le.trans ?_))
      have he := sum_le_sum (s := border g B S) fun e _ => (p.short_piece hx (g e false)).le
      rw [sum_const,smul_eq_mul] at he
      exact he.trans (Nat.mul_le_mul_right _ (border_bound hd (p.inside _ hh) hu))
    refine (card_le_card hu).trans (card_biUnion_le.trans ((sum_le_sum hb).trans ?_))
    rw [sum_const,smul_eq_mul]
    exact (Nat.mul_le_mul_right _ hh).trans (by omega)
  · have hu : Disjoint X (C.biUnion id) := by
      apply disjoint_left.mpr
      intro e he hh
      obtain ⟨B,hb,hb'⟩ := mem_biUnion.mp hh
      exact ht ⟨B,mem_filter.mpr ⟨hb,e,mem_inter.mpr ⟨hb',he⟩⟩⟩
    have := p.short X hx hu v hc
    omega

end LinearArboricity.Terminal.Links
