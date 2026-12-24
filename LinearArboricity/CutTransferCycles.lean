import LinearArboricity.CutTransferQuadGraph
import LinearArboricity.CutTransferQuadScale

/-! Disjoint switch cycles of length divisible by four and at most 100 log n in §11. -/

open Finset Real
open scoped Classical

namespace LinearArboricity.Cut

variable {U I : Type*} [Fintype U] [Fintype I] [Nonempty U] {E : U → U → Prop}
    {ζ t : ℝ} {w : I → ℕ} {S : I → Finset U}

namespace Zones

open Quad

variable {T : Zone ζ → Finset U}

theorem cycles (a : Zones E ζ t T) (h : ArcHypotheses E ζ t) (hm : Mixing ζ)
    {k : ℕ} (hk : k ≤ widthAt (Fintype.card U) ζ 40) :
    ∃ B : Fin k → Finset U,
      (∀ i, B i ⊆ left T ∪ right T ∧ ((B i).card : ℝ) ≤ 100 * log (Fintype.card U) ∧
        ∃ x P, Circuit (both E (left T) (right T)) (B i) x P ∧ (P.length+1)%4 = 0) ∧
      ∀ i j, i ≠ j → Disjoint (B i) (B j) := by
  obtain ⟨r, hr, hl⟩ := h.cycle_radius
  have hd : Disjoint (left T) (right T) := a.sep (.inr (.inl 0)) (.inr (.inl 1)) (by simp)
  have he := h.switch_degree hm
  have hp := h.pos
  have hh := both_degrees hd (lt_of_lt_of_le (by norm_num : (0:ℝ) < 1000) he)
    hm.errors.1 (a.incoming (.inr (.inl 0))).2 (a.outgoing (.inr (.inl 1))).2
  have hs : widthAt (Fintype.card U) ζ 24 ≤ (left T ∪ right T).card :=
    (a.size (.inr (.inl 0))).ge.trans (card_le_card subset_union_left)
  have hn : (left T ∪ right T).Nonempty :=
    card_pos.mp (lt_of_lt_of_le (Nat.cast_pos.mp (lt_of_lt_of_le
      (by positivity) h.switch_width)) hs)
  obtain ⟨B,hB,hB'⟩ := pack (both_symm E (left T) (right T))
    (both_color E hd) ((card_le_univ _).trans_lt hr) hn he (fun x hx ↦ (hh x hx).1)
    (fun x hx ↦ (hh x hx).2) ((h.switch_budget hm hk hl).trans hs)
  refine ⟨B, fun i ↦ ?_, hB'⟩
  obtain ⟨hb,hc,x,P,hc',hx,_⟩ := hB i
  exact ⟨hb, (Nat.cast_le.mpr hc).trans (by push_cast; exact hl), x,P,hc',hx⟩

end Zones
end LinearArboricity.Cut
