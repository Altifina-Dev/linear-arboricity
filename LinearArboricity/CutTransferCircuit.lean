import LinearArboricity.CutTransferDense

/-! A short even cycle in the graph on two successive distance layers. -/

open Finset
open scoped Classical

namespace LinearArboricity.Cut.Quad

variable {U : Type*} {R : U → U → Prop} {S A B D H : Finset U} {c : U → Bool}
    {d k r : ℕ} {u v x y : U}

structure Circuit (R : U → U → Prop) (S : Finset U) (x : U) (P : List U) : Prop where
  distinct : (x :: P).Nodup
  inside : ∀ a ∈ x :: P, a ∈ S
  chain : (x :: (P ++ [x])).IsChain R

theorem Circuit.rotate {P : List U} (h : Circuit R S x (y :: P)) :
    Circuit R S y (P ++ [x]) := by
  constructor
  · rw [← List.cons_append, List.nodup_append_comm]
    exact h.distinct
  · intro a ha
    apply h.inside
    simp at ha ⊢
    tauto
  · rw [List.append_assoc, List.singleton_append, List.isChain_cons_append_cons_cons]
    exact ⟨(List.isChain_cons_cons.mp h.chain).2, (List.isChain_cons_cons.mp h.chain).1,
      by simp⟩

theorem dense_collision (hs : ∀ x y, R x y → R y x) (h : D.card < edges R A D) :
    ∃ x ∈ D, ∃ u ∈ A, ∃ v ∈ A, u ≠ v ∧ R x u ∧ R x v := by
  rw [edges_swap hs] at h
  have hh : ∃ x ∈ D, 1 < (A.filter (R x)).card := by
    by_contra! hh
    exact h.not_ge (by simpa using sum_le_sum (s := D) hh)
  obtain ⟨x,hx,he⟩ := hh
  obtain ⟨u,hu,v,hv,hn⟩ := one_lt_card.mp he
  exact ⟨x,hx,u,(mem_filter.mp hu).1,v,(mem_filter.mp hv).1,hn,
    (mem_filter.mp hu).2,(mem_filter.mp hv).2⟩

theorem short (hs : ∀ x y, R x y → R y x) (hc : ∀ x y, R x y → c x ≠ c y)
    (hn : S.card < 2^r) (hp : S.Nonempty) (hd : ∀ x ∈ S, 6 ≤ (S.filter (R x)).card) :
    ∃ x P, Circuit R S x P ∧ 3 ≤ P.length ∧ P.length ≤ 2*r ∧ P.length % 2 = 1 := by
  obtain ⟨d,hdr,A,H,hw,he⟩ := dense_layers hs hc hn hp (by decide : 0 < 1) hd
  obtain ⟨x,hx,u,hu,v,hv,huv,hxu,hxv⟩ := dense_collision hs
    (A := A) (D := ahead R S A H) (by omega)
  obtain ⟨P,hP,hH,hl,ho,hc'⟩ := hw.joined u hu v hv huv
  have hf := hw.future hc
  have ha (a) (ha : a ∈ A) : a ∉ P := fun hp ↦ disjoint_left.mp hw.disjoint ha (hH a hp)
  have hh : ∀ a ∈ u :: (P ++ [v]), a ∈ A ∪ H := by
    intro a ha
    simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | ha | rfl
    · exact mem_union_left _ hu
    · exact mem_union_right _ (hH _ ha)
    · exact mem_union_left _ hv
  refine ⟨x, u :: (P ++ [v]), ⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · refine List.nodup_cons.mpr ⟨fun h ↦ disjoint_left.mp hf hx (hh _ h), ?_⟩
    rw [List.nodup_cons, List.nodup_append]
    refine ⟨by simp [ha _ hu, huv], hP, by simp, ?_⟩
    rintro a h b hb hab
    obtain rfl : b = v := List.mem_singleton.mp hb
    exact ha _ hv (hab ▸ h)
  · intro a ha
    rcases List.mem_cons.mp ha with rfl | ha
    · exact (mem_filter.mp hx).1
    · exact union_subset hw.current hw.earlier (hh _ ha)
  · rw [List.cons_append, List.append_assoc, List.isChain_cons_cons]
    exact ⟨hxu, List.isChain_cons_append_cons_cons.mpr ⟨hc', hs _ _ hxv, by simp⟩⟩
  all_goals simp only [List.length_cons, List.length_append, List.length_nil]; omega

end LinearArboricity.Cut.Quad
