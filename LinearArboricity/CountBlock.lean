import LinearArboricity.CountMass

/-! Blocked tag mass is controlled by one additional family of
measures at a split. The old density dominates half the new one. -/

open Finset
open scoped Classical

namespace LinearArboricity.Fragments
open TagTest Scale Payment

universe u

variable {V J I W : Type u} [Fintype V] [Fintype J] [Fintype I] [Fintype W]
    {E : Type*} {T : J → I → V → Finset E} {name : E → W} {bit : E → Bool}
    {x : W → Bool} {N k q t : ℝ} {d K n : ℕ} {D : J → Task V K} {X : Finset V}
    {A : J → I → V → ℕ} {B : J → I × Bool → V → ℕ}

open Body Waiting

variable {M : J → V → ℕ} {r : ℕ}

omit [Fintype J] in
theorem part_block (h : Counts T name bit x A B) (a : LevelTests D d q t k X T name bit x)
    (j : J) (i : I) (b : Bool) (Y : Finset V) (hy : Y = (D j).A ∨ Y = (D j).B) :
    ∑ v ∈ Y ∩ X, (density B (k/2) j (i,b) v - density A k j i v) ≤
      L2 d ^ 12 / L4 d * (verts (D j).J).card := by
  rw [← line_sum]
  exact (le_abs_self _).trans (h.scalar a j i b (Or.inl ⟨hy,rfl⟩) (Or.inl rfl) true)

omit [Fintype V] [Fintype J] [Fintype I] [Fintype W] in
theorem Counts.factor (h : Counts T name bit x A B) (j : J) (i : I) (b : Bool) (v : V)
    (hk : 0 < k) :
    density B (k/2) j (i,b) v ≤ 2*density A k j i v := by
  have hh : B j (i,b) v ≤ A j i v := by
    rw [← h.add j i v]
    cases b <;> omega
  unfold density
  rw [show 2*(k/2) = k by ring,← mul_div_assoc]
  field_simp
  exact_mod_cast hh

omit [Fintype J] in
theorem Book.block (z : Book D M d q t A k r)
    (h : Counts T name bit x A B) (a : LevelTests D d q t k X T name bit x)
    (j : J) (i : I) (b : Bool)
    (hu : (D j).A ∪ (D j).B = verts (D j).J) (ha : Disjoint (D j).A (D j).B) :
    ∑ v ∈ X, density B (k/2) j (i,b) v ≤
      ∑ v ∈ X, density A k j i v + 2*(L2 d^12/L4 d * (verts (D j).J).card) := by
  let f v := density B (k/2) j (i,b) v - density A k j i v
  have hh (v) (hv : v ∉ verts (D j).J) : f v = 0 := by
    have hg : B j (i,b) v = 0 := by
      have hh := h.add j i v
      rw [z.absent j i v hv] at hh
      cases b <;> omega
    simp [f,density,z.absent j i v hv,hg]
  have hx : ∑ v ∈ X, f v = ∑ v ∈ (D j).A ∩ X, f v + ∑ v ∈ (D j).B ∩ X, f v := by
    rw [← sum_union (ha.mono inter_subset_left inter_subset_left),
      ← union_inter_distrib_right,hu]
    symm
    exact sum_subset inter_subset_right fun v hv hv' =>
      hh _ (fun h' => hv' (mem_inter.mpr ⟨h',hv⟩))
  rw [add_comm,← sub_le_iff_le_add,← sum_sub_distrib,hx,two_mul]
  exact add_le_add (part_block h a j i b _ (Or.inl rfl)) (part_block h a j i b _ (Or.inr rfl))

end LinearArboricity.Fragments
