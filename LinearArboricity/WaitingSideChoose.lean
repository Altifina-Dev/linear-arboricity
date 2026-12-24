import LinearArboricity.WaitingSideSigns

/-! Set aside tags on the larger side, then create a hub for each
small expander in each group. -/

open Real Finset SimpleGraph
open scoped Classical

namespace LinearArboricity.Terminal.Project
open Signs Splitting Links

variable {I : Type*} {S R : Finset I} {f z : I → Bool}

lemma choose_active (S : Finset I) (f : I → Bool) : ∃ R, Active S f R := by
  let L (b) := S.filter fun e => f e = b
  have hh : ∃ b, (L (!b)).card ≤ (L b).card := by
    rcases le_total (L true).card (L false).card with h|h
    · exact ⟨false,h⟩
    · exact ⟨true,h⟩
  obtain ⟨b,hb⟩ := hh
  obtain ⟨A,hA,hc⟩ := exists_subset_card_eq hb
  have he : Disjoint A (L (!b)) := by
    refine disjoint_left.mpr fun e ha hn => ?_
    have ht := (mem_filter.mp (hA ha)).2.symm.trans (mem_filter.mp hn).2
    cases b <;> contradiction
  refine ⟨A ∪ L (!b),union_subset (hA.trans (filter_subset _ _)) (filter_subset _ _),?_,b,?_⟩
  · have hs : ∑ e ∈ A, value (f e) = ∑ _e ∈ A, value b :=
      sum_congr rfl fun e he => congrArg value (mem_filter.mp (hA he)).2
    have ht : ∑ e ∈ L (!b), value (f e) = ∑ _e ∈ L (!b), value (!b) :=
      sum_congr rfl fun e he => congrArg value (mem_filter.mp he).2
    rw [diff,sum_union he,hs,ht,sum_const,sum_const,hc]
    cases b <;> simp [value]
  · intro e he
    obtain ⟨he,hn⟩ := mem_sdiff.mp he
    by_contra hh
    exact hn (mem_union_right _ (mem_filter.mpr ⟨he,
      (show ∀ x y : Bool, x ≠ y → x = !y by decide) _ _ hh⟩))

variable {J W V : Type*} [Fintype W] [Fintype J] [Fintype V] [Fintype I]
    {tags : J → W → V → Finset I} {large : J → Prop}

noncomputable def bundle (tags : J → W → V → Finset I) (j : J) (i : W) :=
  univ.biUnion (tags j i)

omit [Fintype W] [Fintype J] [Fintype I] in
lemma bundle_mem {a : I} {j : J} {i : W} :
    a ∈ bundle tags j i ↔ ∃ v, a ∈ tags j i v := by
  simp [bundle]

omit [Fintype W] [Fintype J] [Fintype I] in
lemma bundle_unique (hd : Fragments.Distinct tags) {j l : J} {i k : W} {a : I}
    (h : a ∈ bundle tags j i) (h' : a ∈ bundle tags l k) : j = l ∧ i = k := by
  obtain ⟨v,hv⟩ := bundle_mem.mp h
  obtain ⟨u,hu⟩ := bundle_mem.mp h'
  obtain ⟨rfl,rfl,_⟩ := hd _ _ _ _ _ _ _ hv hu
  exact ⟨rfl,rfl⟩

noncomputable def chosen (tags : J → W → V → Finset I) (large : J → Prop)
    (f : I → Bool) (u : J × W) :=
  if large u.1 then ∅ else (choose_active (bundle tags u.1 u.2) f).choose

omit [Fintype W] [Fintype J] [Fintype I] in
lemma chosen_active (tags : J → W → V → Finset I) (large : J → Prop)
    (f : I → Bool) (u : J × W) (hu : ¬large u.1) :
    Active (bundle tags u.1 u.2) f (chosen tags large f u) := by
  rw [chosen,if_neg hu]
  exact (choose_active _ _).choose_spec

omit [Fintype W] [Fintype J] [Fintype I] in
lemma chosen_mem {a : I} {u : J × W} (ha : a ∈ chosen tags large f u) :
    ¬ large u.1 ∧ a ∈ bundle tags u.1 u.2 := by
  by_cases hu : large u.1
  · simp [chosen,hu] at ha
  · exact ⟨hu,(chosen_active _ _ _ _ hu).subset ha⟩

noncomputable def chosen_at (tags : J → W → V → Finset I) (large : J → Prop)
    (f : I → Bool) (a : I) :=
  if h : ∃ u, a ∈ chosen tags large f u then some h.choose else none

omit [Fintype I] in
lemma chosen_at_iff (hd : Fragments.Distinct tags) {a : I} {u : J × W} :
    chosen_at tags large f a = some u ↔ a ∈ chosen tags large f u := by
  rw [chosen_at]
  split
  · next h =>
    rw [Option.some.injEq]
    exact ⟨fun h' => h' ▸ h.choose_spec,fun ha =>
      Prod.ext (bundle_unique hd (chosen_mem h.choose_spec).2 (chosen_mem ha).2).1
        (bundle_unique hd (chosen_mem h.choose_spec).2 (chosen_mem ha).2).2⟩
  · next h => exact iff_of_false (by simp) (fun ha => h ⟨u,ha⟩)

lemma atHub_iff {U : Type*} (p : I → Option U) (v : U) (a : I) :
    a ∈ atHub p v ↔ p a = some v :=
  mem_filter.trans (and_iff_right (mem_univ _))

lemma chosen_hub (hd : Fragments.Distinct tags) (large : J → Prop) (f : I → Bool) (u : J × W) :
    atHub (chosen_at tags large f) u = chosen tags large f u := by
  ext a
  exact (atHub_iff _ _ _).trans (chosen_at_iff hd)

end LinearArboricity.Terminal.Project
