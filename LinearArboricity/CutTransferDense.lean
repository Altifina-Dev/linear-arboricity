import LinearArboricity.CutTransferWave

/-! A pair of successive distance layers with many edges. -/

open Finset
open scoped Classical

namespace LinearArboricity.Cut.Quad

variable {U : Type*} {R : U → U → Prop} {S A B D H : Finset U} {c : U → Bool}
    {d k r : ℕ} {u v x y : U}

theorem Wave.back (h : Wave R c S A H d) (hc : ∀ x y, R x y → c x ≠ c y) :
    edges R (ahead R S A H) (A ∪ H) ≤ edges R (ahead R S A H) A := by
  refine le_trans (edges_split (B := A) (H := ∅) ?_) ?_
  · intro x hx y hy hr
    exact Or.inl ((mem_union.mp hy).resolve_right fun hu ↦ disjoint_left.mp (h.future hc) hx
      (h.closed x (mem_filter.mp hx).1 y hu hr))
  · simp [edges]

theorem dense_layers (hs : ∀ x y, R x y → R y x) (hc : ∀ x y, R x y → c x ≠ c y)
    (hn : S.card < 2^r) (hp : S.Nonempty) (hk : 0 < k)
    (hd : ∀ x ∈ S, 6*k ≤ (S.filter (R x)).card) :
    ∃ d < r, ∃ A H, Wave R c S A H d ∧
      k*(A.card + (ahead R S A H).card) < edges R A (ahead R S A H) := by
  by_contra! h
  have grow (d : ℕ) (hd' : d ≤ r) :
      ∃ A H, Wave R c S A H d ∧ 2^d ≤ A.card ∧ edges R A H ≤ 2*k*A.card := by
    induction d with
    | zero =>
      obtain ⟨x,hx⟩ := hp
      exact ⟨{x}, ∅, Wave.start _ _ hx, by simp, by simp [edges]⟩
    | succ d ih =>
      obtain ⟨A,H,hw,ha,hh⟩ := ih (by omega)
      let D := ahead R S A H
      have he : edges R A D ≤ k*(A.card + D.card) := h d hd' A H hw
      have hl : 6*k*A.card ≤ edges R A H + edges R A D := by
        have hb : 6*k*A.card ≤ edges R A S := by
          simpa [mul_comm] using sum_le_sum (s := A) (fun x hx ↦ hd x (hw.current hx))
        refine hb.trans (edges_split ?_)
        intro x hx y hy hr
        by_cases hhy : y ∈ H
        · exact Or.inl hhy
        exact Or.inr (mem_filter.mpr ⟨hy,hhy,x,hx,hr⟩)
      have hg : 2*A.card ≤ D.card := by
        apply Nat.le_of_mul_le_mul_left _ hk
        nlinarith only [hl, he, hh]
      refine ⟨D, A ∪ H, hw.advance hs hc, by rw [pow_succ, Nat.mul_comm]; omega,
        (hw.back hc).trans ?_⟩
      rw [edges_swap hs]
      exact he.trans (by nlinarith only [Nat.mul_le_mul_left k (show A.card ≤ D.card by omega)])
  obtain ⟨A,H,hw,ha,_⟩ := grow r le_rfl
  exact not_lt.mpr (ha.trans (card_le_card hw.current)) hn

end LinearArboricity.Cut.Quad
