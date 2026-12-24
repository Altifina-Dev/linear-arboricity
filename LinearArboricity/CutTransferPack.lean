import LinearArboricity.CutTransferDelete

/-! Packing many disjoint short cycles of length divisible by four. -/

open Finset
open scoped Classical

namespace LinearArboricity.Cut.Quad

variable {U : Type*} {R : U → U → Prop} {S A B D H : Finset U} {c : U → Bool}
    {d k r : ℕ} {u v x y : U}

theorem pack {δ : ℝ} (hs : ∀ x y, R x y → R y x) (hc : ∀ x y, R x y → c x ≠ c y)
    (hn : S.card < 2^r) (hp : S.Nonempty) (hd : 1000 ≤ δ)
    (hl : ∀ x ∈ S, δ/2 ≤ ((S.filter (R x)).card : ℝ))
    (hu : ∀ x ∈ S, ((S.filter (R x)).card : ℝ) ≤ 2*δ)
    (hm : 16 * (k * (4*r+4)) ≤ S.card) :
    ∃ T : Fin k → Finset U, (∀ i, T i ⊆ S ∧ (T i).card ≤ 4*r+4 ∧ Found R (T i) r) ∧
      ∀ i j, i ≠ j → Disjoint (T i) (T j) := by
  induction k with
  | zero => exact ⟨fun _ ↦ ∅, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩
  | succ k ih =>
    rw [Nat.succ_mul k] at hm
    obtain ⟨T,ht,hs'⟩ := ih (by omega)
    let H := univ.biUnion T
    have hh : H.card ≤ k * (4*r+4) := by
      exact card_biUnion_le.trans (by
        simpa using sum_le_sum (s := univ) (fun i _ ↦ (ht i).2.1))
    have hj := delete_dense hs hp hd hl hu (H := H) (by omega)
    obtain ⟨x,P,h,hp',hl'⟩ := find_quad hs hc ((card_le_card sdiff_subset).trans_lt hn) hj
    let B := (x :: P).toFinset
    have hb : B ⊆ S \ H := fun a ha ↦ h.inside _ (List.mem_toFinset.mp ha)
    have hd' (i : Fin k) : Disjoint B (T i) := by
      refine disjoint_left.mpr fun a ha hi ↦ (mem_sdiff.mp (hb ha)).2 ?_
      exact mem_biUnion.mpr ⟨i,mem_univ _,hi⟩
    refine ⟨Fin.cons B T, ?_, ?_⟩
    · intro i
      cases i using Fin.cases with
      | zero =>
        rw [Fin.cons_zero]
        refine ⟨hb.trans sdiff_subset, ?_, x,P,⟨h.distinct,
          fun _ ha ↦ List.mem_toFinset.mpr ha, h.chain⟩,hp',hl'⟩
        rw [show B = (x :: P).toFinset from rfl, List.toFinset_card_of_nodup h.distinct]
        exact hl'
      | succ i =>
        rw [Fin.cons_succ]
        exact ht i
    · intro i j hij
      cases i using Fin.cases <;> cases j using Fin.cases
      · exact False.elim (hij rfl)
      · simpa only [Fin.cons_zero, Fin.cons_succ] using hd' _
      · simpa only [Fin.cons_zero, Fin.cons_succ] using (hd' _).symm
      · rw [Fin.cons_succ, Fin.cons_succ]
        exact hs' _ _ (fun h ↦ hij (congrArg Fin.succ h))

end LinearArboricity.Cut.Quad
