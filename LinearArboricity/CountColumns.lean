import LinearArboricity.CountCuts

/-! A scalar neighborhood test for reciprocal shares also gives the
column bound in the cut-transfer lemma. -/

open Finset
open scoped Classical

namespace LinearArboricity.Fragments
open TagTest Scale Payment

universe u

variable {V J I W : Type u} [Fintype V] [Fintype J] [Fintype I] [Fintype W]
    {E : Type*} {T : J → I → V → Finset E} {name : E → W} {bit : E → Bool}
    {x : W → Bool} {N k q t : ℝ} {d K n : ℕ} {D : J → Task V K} {X : Finset V}
    {A : J → I → V → ℕ} {B : J → I × Bool → V → ℕ}

open SimpleGraph Body

attribute [local instance 2500] Body.adjDec

theorem column_budget (h : Pool.Large d) {p : ℝ} (ht : 0 < t)
    (hp : 1 / L2 d ^ 12 ≤ p) :
    (L2 d^12/L4 d*t) / (t*p) ≤ 1/(L3 d^9)^4 := by
  have ha := h.regular.pos
  have hb := ha.trans_le (three_lower h)
  have hc := h.pos
  have he : 0 < p := (by positivity : 0 < 1 / L2 d^12).trans_le hp
  have hu : L2 d^24 * L3 d^36 ≤ L4 d := small_power h (by decide)
  calc
    _ = L2 d^12 / L4 d / p := by field_simp
    _ ≤ L2 d^12 / L4 d / (1/L2 d^12) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hp
    _ = L2 d^24 / L4 d := by field_simp
    _ ≤ _ := by
      rw [← pow_mul,div_le_div_iff₀ hc (by positivity),one_mul]
      exact hu

structure Panels (D : Task V K) : Prop where
  inside : ∀ a, panelSide D a ⊆ verts D.J
  across : ∀ a v, v ∈ panelSide D (!a) → D.Q.neighborFinset v ⊆ panelSide D a

omit [Fintype J] in
theorem Counts.column (h : Counts T name bit x A B)
    (a : LevelTests D d q t k X T name bit x) (hd : Pool.Large d)
    (j : J) (i : I) (b r : Bool) (hc : Panels (D j))
    (ht : 0 < t) (he : Expander (D j).J d)
    (v : ↥(panelSide (D j) (!r))) :
    |∑ y, matrix (D j) d t r y v *
      (density B (k/2) j (i,b) y.val - density A k j i y.val)| ≤ 1/(L3 d^9)^4 := by
  have hv := hc.inside _ v.property
  have hp := he.share_le hd.regular hv
  have hr : (D j).Region q t ((D j).Q.neighborFinset v.val) t :=
    Or.inr ⟨_,hv,Or.inl ⟨rfl,rfl⟩⟩
  have hu := h.scalar a j i b hr (g := fun w => 1/share d (D j).J w) (Or.inr rfl) false
  let g y := density B (k/2) j (i,b) y - density A k j i y
  unfold matrix
  rw [col_sum _ _ _ _ g v (hc.across r _ v.property),abs_div,
    abs_of_pos (mul_pos ht ((one_div_pos.mpr (pow_pos hd.regular.pos _)).trans_le hp))]
  exact (div_le_div_of_nonneg_right hu (mul_nonneg ht.le
    (share_nonneg hd.regular _ _))).trans (column_budget hd ht hp)

end LinearArboricity.Fragments
