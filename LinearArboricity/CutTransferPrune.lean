import LinearArboricity.CutTransferZoneFill

/-! Pruning a dense symmetric relation to obtain a minimum degree bound. -/

open Finset
open scoped Classical

namespace LinearArboricity.Cut.Quad

variable {U : Type*} {R : U → U → Prop} {S A B D H : Finset U} {c : U → Bool}
    {d k r : ℕ} {u v x y : U}

noncomputable def edges (R : U → U → Prop) (A B : Finset U) :=
  ∑ x ∈ A, (B.filter (R x)).card

theorem edges_swap (hs : ∀ a b, R a b → R b a) (A B : Finset U) :
    edges R A B = edges R B A := by
  simp only [edges, card_filter]
  rw [sum_comm]
  exact sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦
    if_congr ⟨hs j i, hs i j⟩ rfl rfl

theorem edges_mono {T : U → U → Prop} (ht : ∀ x ∈ A, ∀ y ∈ B, R x y → T x y)
    (ha : A ⊆ S) (hb : B ⊆ H) : edges R A B ≤ edges T S H := by
  unfold edges
  refine le_trans (sum_le_sum (s := A) (g := fun x ↦ (H.filter (T x)).card) ?_)
    (sum_le_sum_of_subset_of_nonneg ha (by intros; omega))
  intro x hx
  exact card_le_card fun y hy ↦ mem_filter.mpr
    ⟨hb (mem_filter.mp hy).1, ht x hx y (mem_filter.mp hy).1 (mem_filter.mp hy).2⟩

theorem edges_split (h : ∀ x ∈ A, ∀ y ∈ S, R x y → y ∈ B ∨ y ∈ H) :
    edges R A S ≤ edges R A B + edges R A H := by
  unfold edges
  rw [← sum_add_distrib]
  refine sum_le_sum fun x hx ↦ le_trans (card_le_card ?_) (card_union_le _ _)
  intro y hy
  obtain ⟨hy, hxy⟩ := mem_filter.mp hy
  exact mem_union.mpr ((h x hx y hy hxy).imp (fun hi ↦ mem_filter.mpr ⟨hi,hxy⟩)
    (fun hi ↦ mem_filter.mpr ⟨hi,hxy⟩))

theorem edges_drop (hs : ∀ a b, R a b → R b a) (S : Finset U) (x : U) :
    edges R S S ≤ edges R (S.erase x) (S.erase x) + 2 * (S.filter (R x)).card := by
  have he (A : Finset U) : edges R S A ≤ edges R (S.erase x) A + (S.filter (R x)).card
      ∨ ¬ A ⊆ S := by
    by_cases h : A ⊆ S
    swap
    · exact Or.inr h
    left
    by_cases hx : x ∈ S
    · unfold edges
      rw [← sum_erase_add _ _ hx]
      exact Nat.add_le_add_left (card_le_card (filter_subset_filter _ h)) _
    · simp [erase_eq_of_notMem hx]
  have hi := (he S).resolve_right (not_not.mpr Subset.rfl)
  have hj := (he (S.erase x)).resolve_right (not_not.mpr (erase_subset _ _))
  rw [edges_swap hs (S.erase x) S] at hi
  omega

theorem prune (hs : ∀ a b, R a b → R b a) (h : 2*k*S.card < edges R S S) :
    ∃ B ⊆ S, B.Nonempty ∧ ∀ x ∈ B, k ≤ (B.filter (R x)).card := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases he : ∀ x ∈ S, k ≤ (S.filter (R x)).card
    · refine ⟨S, Subset.rfl, ?_, he⟩
      by_contra hn
      simp [edges, not_nonempty_iff_eq_empty.mp hn] at h
    push_neg at he
    obtain ⟨x, hx, hc⟩ := he
    have hh := edges_drop hs S x
    have hd : 2*k*(S.erase x).card < edges R (S.erase x) (S.erase x) := by
      rw [← Nat.succ_pred_eq_of_pos (card_pos.mpr ⟨x,hx⟩), Nat.mul_succ, Nat.pred_eq_sub_one] at h
      rw [card_erase_of_mem hx]
      omega
    obtain ⟨B,hB,hb⟩ := ih _ (erase_ssubset hx) hd
    exact ⟨B, hB.trans (erase_subset _ _), hb⟩

end LinearArboricity.Cut.Quad
