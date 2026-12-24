import LinearArboricity.WaitingNeighbors
import LinearArboricity.SamplingScale

/-! Adding tests for the sets of the exterior theorem. Arbitrary
further measures may be protected in the same transfer. -/

open Finset Real
open scoped Classical

namespace LinearArboricity.Protect

universe u v w

variable {V : Type u} [Fintype V] {I : Type v} [Fintype I] {J : Type w} [Fintype J]
    {d K : ℕ} {A : Finset (Finset V)} {μ : I → V → ℝ} {a : I → ℝ}
    {ν : J → V → ℝ} {b : J → ℝ}

noncomputable def exterior (A : Finset (Finset V)) (i : ↥A) := indicator i.val
noncomputable def exteriorSize (A : Finset (Finset V)) (i : ↥A) := (i.val.card : ℝ)

theorem exterior_measures (ha : ExteriorFamily A d)
    (hd : log d^12 ≤ (d : ℝ) ^ (0.04 : ℝ)) :
    Measures (exterior A) (exteriorSize A) 3 d := by
  refine ⟨?_,?_,fun i => hd.trans (ha.size _ i.property).1,?_⟩
  · intro i v
    unfold exterior indicator
    split <;> norm_num
  · intro i
    unfold exterior exteriorSize
    rw [indicator_sum,inter_univ]
  · intro v
    apply le_trans _ (ha.overlap v)
    apply card_le_card_of_injOn Subtype.val _ (fun _ _ _ _ he => Subtype.ext he)
    intro i hi
    have hh := (mem_filter.mp hi).2
    exact mem_filter.mpr ⟨i.property,by by_contra hn; simp [exterior,indicator,hn] at hh⟩


theorem Measures.combine {L : ℕ} (h : Measures μ a K d) (h' : Measures ν b L d)
    (hd : 2 ≤ d) :
    Measures (Sum.elim μ ν) (Sum.elim a b) (max K L + 1) d := by
  refine ⟨?_,?_,?_,?_⟩
  · rintro (i|i) v
    · exact h.range i v
    · exact h'.range i v
  · rintro (i|i)
    · exact h.bound i
    · exact h'.bound i
  · rintro (i|i)
    · exact h.large i
    · exact h'.large i
  · intro v
    rw [card_filter,Fintype.sum_sum_type]
    have he := h.overlap v
    have hf := h'.overlap v
    rw [card_filter] at he hf
    have hd' : 1 ≤ d := by omega
    have hx : d^K + d^L ≤ d^(max K L + 1) := by
      rw [pow_succ]
      calc
        _ ≤ d^(max K L) + d^(max K L) := Nat.add_le_add
          (Nat.pow_le_pow_right hd' (le_max_left _ _))
          (Nat.pow_le_pow_right hd' (le_max_right _ _))
        _ = d^(max K L)*2 := (Nat.mul_two _).symm
        _ ≤ _ := Nat.mul_le_mul_left _ hd
    exact (Nat.add_le_add he hf).trans hx

end LinearArboricity.Protect
