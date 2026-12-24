import LinearArboricity.Fair

/-! The vacancy budget of a copy. Edges in the distinguished bin
may be removed, and every other bin has constant fractional value. -/

open Finset
open scoped Classical

namespace LinearArboricity.Balance

universe u v w
variable {E : Type u} {V : Type v} {W : Type w} [Fintype E] [Fintype V] [Fintype W]
    {s t : E → V} {u : V → W} {f : E → ℝ}

open Potential

variable {X Y M : Finset E} {t α : ℝ} {i : Bool}

theorem share_pos (ht : 0 ≤ t ∧ t ≤ 1) (i : Bool) : 0 ≤ share t i := by
  cases i
  · exact sub_nonneg.mpr ht.2
  · exact ht.1

omit [Fintype E] in
theorem target_sum (X : Finset E) (f : E → ℝ) (i : Bool) :
    target X f i = ∑ e ∈ X, share (f e) i := by
  cases i
  · change (X.card : ℝ) - ∑ e ∈ X, f e = ∑ e ∈ X, (1 - f e)
    rw [sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one]
  · rfl

omit [Fintype E] in
theorem target_const (hc : ∀ e ∈ X, f e = α) (i : Bool) :
    target X f i = share α i * X.card := by
  rw [target_sum]
  apply Eq.trans (b := ∑ _e ∈ X, share α i)
  · exact sum_congr rfl fun e he => by rw [hc _ he]
  · rw [sum_const,nsmul_eq_mul,mul_comm]

omit [Fintype E] in
theorem target_union [DecidableEq E] (h : Disjoint X Y) (f : E → ℝ) (i : Bool) :
    target (X ∪ Y) f i = target X f i + target Y f i := by
  simp only [target_sum,sum_union h]

omit [Fintype E] in
theorem target_capacity [DecidableEq E] (h : X ⊆ Y)
    (ht : 0 ≤ t ∧ t ≤ 1) (ha : 0 ≤ α ∧ α ≤ 1)
    (hc : ∀ e ∈ Y, e ∉ X → f e = α)
    (he : (∑ e ∈ X \ M, f e) + ((X.card : ℝ)-(X \ M).card)*t = α*X.card)
    (i : Bool) : target (Y \ M) f i ≤ share α i * Y.card := by
  let Z := (Y \ M) \ (X \ M)
  have hz : Z ⊆ Y \ X := by
    intro e hh
    obtain ⟨hl,hr⟩ := mem_sdiff.mp hh
    exact mem_sdiff.mpr ⟨(mem_sdiff.mp hl).1,fun hx =>
      hr (mem_sdiff.mpr ⟨hx,(mem_sdiff.mp hl).2⟩)⟩
  have ht' : (Z.card : ℝ) ≤ Y.card - (X.card : ℝ) := by
    have hh := card_le_card hz
    rw [card_sdiff_of_subset h] at hh
    rw [le_sub_iff_add_le]
    exact_mod_cast (show Z.card + X.card ≤ Y.card by have := card_le_card h; omega)
  have hd : Disjoint (X \ M) Z := disjoint_sdiff
  have hu : X \ M ∪ Z = Y \ M := by
    ext e
    simp only [Z,mem_union,mem_sdiff]
    have h' : e ∈ X → e ∈ Y := fun he => h he
    tauto
  have hf : ∀ e ∈ Z, f e = α := fun e hh =>
    hc _ (mem_sdiff.mp (hz hh)).1 (mem_sdiff.mp (hz hh)).2
  have hn : ((X \ M).card : ℝ) ≤ X.card := Nat.cast_le.mpr (card_le_card sdiff_subset)
  rw [← hu,target_union hd,target_const hf,target_eq he]
  linarith only [mul_le_mul_of_nonneg_left ht' (share_pos ha i),
    mul_nonneg (share_pos ht i) (sub_nonneg.mpr hn)]

end LinearArboricity.Balance
