import LinearArboricity.CutTransferQuad

/-! After deleting a small set the remaining graph is still dense enough for a switch. -/

open Finset
open scoped Classical

namespace LinearArboricity.Cut.Quad

variable {U : Type*} {R : U → U → Prop} {S A B D H : Finset U} {c : U → Bool}
    {d k r : ℕ} {u v x y : U}

theorem edges_delete (hs : ∀ x y, R x y → R y x) (S H : Finset U) :
    edges R S S ≤ edges R (S \ H) (S \ H) + 2 * edges R (S ∩ H) S := by
  have he (A : Finset U) : edges R A S ≤ edges R A (S \ H) + edges R A (S ∩ H) := by
    refine edges_split fun _ _ y hy _ ↦ ?_
    by_cases h : y ∈ H
    · exact Or.inr (mem_inter.mpr ⟨hy,h⟩)
    · exact Or.inl (mem_sdiff.mpr ⟨hy,h⟩)
  have hi := he S
  have hj := he (S \ H)
  rw [edges_swap hs S (S \ H), edges_swap hs S (S ∩ H)] at hi
  rw [edges_swap hs (S \ H) (S ∩ H)] at hj
  have hk : edges R (S ∩ H) (S \ H) ≤ edges R (S ∩ H) S :=
    edges_mono (fun _ _ _ _ h ↦ h) Subset.rfl sdiff_subset
  omega

theorem delete_dense {δ : ℝ} (hs : ∀ x y, R x y → R y x)
    (hp : S.Nonempty) (hd : 1000 ≤ δ)
    (hl : ∀ x ∈ S, δ/2 ≤ ((S.filter (R x)).card : ℝ))
    (hu : ∀ x ∈ S, ((S.filter (R x)).card : ℝ) ≤ 2*δ)
    (hh : 16*H.card ≤ S.card) : 144*(S \ H).card < edges R (S \ H) (S \ H) := by
  have hp' : (0 : ℝ) < S.card := Nat.cast_pos.mpr (card_pos.mpr hp)
  have he : (S.card : ℝ) * (δ/2) ≤ edges R S S := by
    simpa [edges] using sum_le_sum (s := S) hl
  have hf : (edges R (S ∩ H) S : ℝ) ≤ (S ∩ H).card * (2*δ) := by
    simpa [edges] using sum_le_sum (s := S ∩ H)
      (fun x hx ↦ hu x (mem_inter.mp hx).1)
  have hi : 16*((S ∩ H).card : ℝ) ≤ S.card := by
    exact_mod_cast (Nat.mul_le_mul_left 16 (card_le_card inter_subset_right)).trans hh
  have hj := (Nat.cast_le (α := ℝ)).mpr (edges_delete hs S H)
  push_cast at hj
  have hk : 144 * (S.card : ℝ) < edges R (S \ H) (S \ H) := by
    linarith only [hp', he, hf, hj, mul_le_mul_of_nonneg_right hi
      (by linarith only [hd] : 0 ≤ δ), mul_le_mul_of_nonneg_right hd hp'.le]
  have hk' : 144*S.card < edges R (S \ H) (S \ H) := by exact_mod_cast hk
  exact lt_of_le_of_lt (Nat.mul_le_mul_left _ (card_le_card sdiff_subset)) hk'

end LinearArboricity.Cut.Quad
