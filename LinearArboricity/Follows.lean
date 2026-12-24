import LinearArboricity.Allowed

/-! Taking all flexible edges in a child gives the upper bounds for
both kinds of ordinary test. The actual choice among them is irrelevant. -/

open Finset Real SimpleGraph
open scoped Classical

namespace LinearArboricity.Splitting
open Diffusion Potential Scale

universe u

variable {V C I : Type u} [Fintype V] [Fintype C] [Fintype I] {G : SimpleGraph V}
    {α σ b : ℝ} {τ : Bool → ℝ} {D K s g : ℕ} {S T : C → Finset (Sym2 V)}
    {n : C → ℝ} {R : I → Finset (Sym2 V)} {E P : Finset (Sym2 V)}
    {z u : Sym2 V → Bool} {i : Bool}

def Follows {J : Type*} (F E : Finset J) (z u : J → Bool) (i : Bool) : Prop :=
  ∀ e ∈ F, e ∈ E ∧ (z e ∨ u e = i)

section
variable {J : Type*} {A B : Finset J} {p a w w' : ℝ} {x y : J → Bool}

theorem Follows.bound (h : Follows B A x y i) (ha : 0 ≤ a)
    (hx : hits A x true - p*A.card ≤ w)
    (hy : hits (A.filter fun e => x e = false) y i -
      a*(A.filter fun e => x e = false).card ≤ w') :
    (B.card : ℝ) ≤ (a+p)*A.card + w + w' := by
  let M := A.filter fun e => x e = false
  have hh : B ⊆ (A.filter fun e => x e = true) ∪ M.filter (fun e => y e = i) := by
    intro e he
    obtain ⟨he',ht⟩ := h e he
    by_cases hc : x e = true
    · exact mem_union_left _ (mem_filter.mpr ⟨he',hc⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨mem_filter.mpr ⟨he',by simpa using hc⟩,
      ht.resolve_left hc⟩)
  have hc : (B.card : ℝ) ≤ hits A x true + hits M y i := by
    unfold hits
    rw [← Nat.cast_add]
    exact Nat.cast_le.mpr ((card_le_card hh).trans (card_union_le _ _))
  have hm : (M.card : ℝ) ≤ A.card := Nat.cast_le.mpr (card_le_card (filter_subset _ _))
  change hits M y i - a*M.card ≤ w' at hy
  linarith only [hc,hx,hy,mul_le_mul_of_nonneg_left hm ha]

theorem chance_small {t : ℕ} (ht : t ≤ 499) (d : Transfer.Large K D) :
    chance D ≤ 1/(2*log D^t) := by
  have hp := d.pos
  have hl := d.log
  apply one_div_le_one_div_of_le (by positivity)
  apply le_trans (mul_le_mul_of_nonneg_right (by linarith : 2 ≤ log D) (pow_nonneg hp.le t))
  rw [← pow_succ']
  exact pow_le_pow_right₀ (by linarith) (by omega)

end

end LinearArboricity.Splitting
