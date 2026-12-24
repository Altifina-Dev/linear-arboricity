import LinearArboricity.CutTransferRows
import LinearArboricity.CutTransferReturnClaim

/-! Disjoint return paths covering all available vertices, §11. -/

open Finset Real
open scoped Classical

namespace LinearArboricity.Cut.ArcHypotheses

variable {U : Type*} [Fintype U] [Nonempty U] {E : U → U → Prop} {ζ t : ℝ} {A : Finset U}

theorem return_paths (h : ArcHypotheses E ζ t)
    (hx : (Aᶜ.card : ℝ) ≤ (2/ζ^12) * Fintype.card U)
    (hin : ∀ v, ((Aᶜ.filter fun u ↦ E u v).card : ℝ) ≤ 3/ζ^12 * t)
    (hout : ∀ u, ((Aᶜ.filter fun v ↦ E u v).card : ℝ) ≤ 3/ζ^12 * t)
    (B C : Finset U) (hc : C.card = B.card)
    (hm : ⌊(Fintype.card U : ℝ)/ζ^40⌋₊ ≤ B.card)
    (hB : GoodLayer E (ζ^50) t (1/ζ^4) (B.card / (Fintype.card U : ℝ)) B)
    (hC : GoodLayer (fun v u ↦ E u v) (ζ^50) t (1/ζ^4) (C.card / (Fintype.card U : ℝ)) C)
    (hd : Disjoint B C) (hba : Disjoint B A) (hca : Disjoint C A) (div : B.card ∣ A.card) :
    ∃ (k : ℕ) (T : Fin k → Finset U) (f : ∀ j, B ≃ rowAt B C T j),
      A.card = k * B.card ∧ PartitionRows A B C T ∧
      (∀ u : B, (f 0 u : U) = u) ∧ (∀ i ≤ k, ∀ u : B, E (f i u) (f (i+1) u)) ∧
      Function.Injective (fun p : B × Fin (k+2) ↦ (f p.2 p.1 : U)) ∧
      ∀ u : U, u ∈ A ∪ B ∪ C ↔ ∃ x : B, ∃ i : Fin (k+2), (f i x : U) = u := by
  obtain ⟨k, hk⟩ := div
  rw [mul_comm] at hk
  have ha : 0 < A.card := Nat.cast_pos.mp (h.available hx).1
  have hk' : 0 < k ∧ 0 < B.card := by
    rw [hk] at ha
    constructor <;> apply Nat.pos_of_ne_zero <;> intro he <;> simp [he] at ha
  letI : Nonempty (Fin k) := ⟨⟨0,hk'.1⟩⟩
  have hi : Fintype.card (Fin k) ≤ Fintype.card U := by
    rw [Fintype.card_fin]
    exact (Nat.le_mul_of_pos_right k hk'.2).trans (hk.symm.le.trans (card_le_univ A))
  obtain ⟨S, hs, hu⟩ := templates hk
  obtain ⟨e, he⟩ := h.return_layers hx hin hout B C hc hm hB hC S hi hs
  let T (i : Fin k) := ((S i).image e).image Subtype.val
  have hp : PartitionRows A B C T := by
    refine ⟨hd, hba, hca, fun i u h ↦ ?_, fun u h ↦ (hu e u).mp h⟩
    obtain ⟨a, _, rfl⟩ := mem_image.mp h
    exact a.property
  obtain ⟨f, hf, he'⟩ := tracks (B := B) (C := C) (T := T) (E := E)
    (fun X Y hX hY ↦ (he X Y hX hY).2.2.2)
  exact ⟨k, T, f, hk, hp, hf, he', hp.distinct f, hp.covered f⟩

end LinearArboricity.Cut.ArcHypotheses
