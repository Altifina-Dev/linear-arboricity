import LinearArboricity.WalkTransfer

/-! Tests for different groups may share the same vertex. They never
charge the same edge, so their overlap bound remains unchanged. -/

open Finset
open scoped Classical

namespace LinearArboricity.Transfer

variable {V K : Type*} [Fintype K] {I : K → Type*} [∀ k, Fintype (I k)]
    {P : Finset (Sym2 V)} {D : ℕ} {ψ : ∀ k, I k → ↥P → ℝ}

theorem Tests.join (h : ∀ k, Tests P (ψ k) D)
    (apart : ∀ k j i l e, 0 < ψ k i e → 0 < ψ j l e → k = j) :
    Tests P (fun z : Sigma I => ψ z.1 z.2) D := by
  refine ⟨fun z => (h z.1).test z.2,fun z => (h z.1).support z.2,?_⟩
  intro e
  by_cases hn : ∃ k i, 0 < ψ k i e
  · obtain ⟨k,i,hi⟩ := hn
    let S := univ.filter fun l => 0 < ψ k l e
    have hs : (univ.filter fun z : Sigma I => 0 < ψ z.1 z.2 e) ⊆ S.image (Sigma.mk k) := by
      rintro ⟨j,l⟩ he
      have hh : 0 < ψ j l e := (mem_filter.mp he).2
      have eq := apart k j i l e hi hh
      subst j
      exact mem_image.mpr ⟨l,mem_filter.mpr ⟨mem_univ _,hh⟩,rfl⟩
    exact (Nat.cast_le.mpr ((card_le_card hs).trans card_image_le)).trans ((h k).overlap e)
  · have hh : (univ.filter fun z : Sigma I => 0 < ψ z.1 z.2 e) = ∅ := by
      exact eq_empty_iff_forall_notMem.mpr fun z hz => hn ⟨z.1,z.2,(mem_filter.mp hz).2⟩
    rw [hh,card_empty,Nat.cast_zero]
    exact (Real.exp_pos _).le

end LinearArboricity.Transfer
