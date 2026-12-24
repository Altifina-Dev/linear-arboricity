import LinearArboricity.WaitingSideChoose

/-! The canonical assignment to one potential hub for every
expander and every group. Hubs of large expanders stay empty. -/

open Real Finset SimpleGraph
open scoped Classical

namespace LinearArboricity.Terminal.Project
open Signs Splitting Links

universe u

variable {V J W : Type u} [Fintype W] [Fintype J] [Fintype V]
    {I : Type*} [Fintype I] {tags : J → W → V → Finset I} {large : J → Prop}
    {f z : I → Bool} {place : I → (W × V) × Bool} {w : J → ℝ} {K k d : ℕ}

noncomputable def prepare (tags : J → W → V → Finset I) (large : J → Prop)
    (place : I → (W × V) × Bool) (f : I → Bool) : Input (W × V) I (J × W) where
  place := place
  node := chosen_at tags large f
  side := f

omit [Fintype I] in
lemma prepare_groups (hd : Fragments.Distinct tags)
    (hp : ∀ j i v a, a ∈ tags j i v → (place a).1 = (i,v))
    (hf : ∀ i v, ∑ j, ((tags j i v).card : ℝ) ≤ 2*2)
    (large : J → Prop) (f : I → Bool) :
    Groups (prepare tags large place f) tags Prod.fst Prod.snd large := by
  refine ⟨?_,?_,?_,?_,hp,hd,hf⟩
  · intro a u h
    obtain ⟨v,hv⟩ := bundle_mem.mp (chosen_mem ((chosen_at_iff (large := large) (f := f) hd).mp h)).2
    exact (congrArg Prod.fst (hp _ _ _ a hv)).symm
  · intro j u hu v hv he
    exact Prod.ext ((mem_filter.mp hu).2.trans (mem_filter.mp hv).2.symm) he
  · intro j hj i v a ha
    cases he : (prepare tags large place f).node a with
    | none => rfl
    | some u =>
      have hh := chosen_mem ((chosen_at_iff (large := large) (f := f) hd).mp he)
      have ht := bundle_unique hd hh.2 (bundle_mem.mpr ⟨v,ha⟩)
      exact False.elim (hh.1 (ht.1 ▸ hj))
  · intro j i v a ha u hu
    exact (bundle_unique hd (chosen_mem ((chosen_at_iff (large := large) (f := f) hd).mp hu)).2
      (bundle_mem.mpr ⟨v,ha⟩)).1

lemma prepare_limits (hd : Fragments.Distinct tags) (hk : Fintype.card W ≤ k)
    (hw : ∀ j, 1 ≤ w j) (hn : 2 ≤ d^K)
    (hb : ∀ j, ¬ large j → ∀ i, (bundle tags j i).card + 2 ≤ d^K)
    (hu : ∀ j, ¬ large j → ∀ i, ((bundle tags j i).card:ℝ) + 2 ≤ 2*w j)
    (place : I → (W × V) × Bool) (f : I → Bool) :
    Limits (prepare tags large place f) Prod.fst w k K d := by
  refine ⟨?_,?_,?_,?_,fun j => zero_le_one.trans (hw j)⟩
  · intro u
    simp only [prepare,chosen_hub hd]
    by_cases h : large u.1
    · simp [chosen,h]
    · exact (chosen_active _ _ _ _ h).balanced
  · intro u
    simp only [prepare,chosen_hub hd]
    by_cases h : large u.1
    · simpa only [chosen,if_pos h,card_empty,zero_add] using hn
    · exact (Nat.add_le_add_right (card_le_card (chosen_active _ _ _ _ h).subset) _).trans
        (hb _ h _)
  · intro u
    simp only [prepare,chosen_hub hd]
    by_cases h : large u.1
    · rw [chosen,if_pos h,card_empty,Nat.cast_zero]
      linarith only [hw u.1]
    · exact (add_le_add (Nat.cast_le.mpr (card_le_card (chosen_active _ _ _ _ h).subset))
        le_rfl).trans (hu _ h _)
  · intro j
    refine le_trans ?_ hk
    rw [← card_univ]
    refine card_le_card_of_injOn Prod.snd (fun _ _ => mem_univ _) ?_
    intro u hu v hv he
    exact Prod.ext ((mem_filter.mp hu).2.trans (mem_filter.mp hv).2.symm) he

end LinearArboricity.Terminal.Project
