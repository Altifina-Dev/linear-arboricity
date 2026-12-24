import LinearArboricity.FullLocalWitness

/-! Count witnesses from an arbitrary orientation of the ball of
radius 2g. In particular no acyclicity of the orientation is required. -/

open Finset SimpleGraph
open scoped Classical

namespace LinearArboricity.Potential

universe u

variable {V : Type u} [Fintype V] {G : SimpleGraph V} {v x : V}
    {U A : Finset V} {F : Finset (Sym2 V)} {s g : ℕ}

private theorem oriented_weights {d L : ℝ} (hl : 0 < L)
    (hd : ∀ x, (G.degree x : ℝ) ≤ d) (hp : 0 ≤ d)
    (R : V → V → Prop)
    (hr : ∀ x ∈ U, ∀ y ∈ U, G.Adj x y → (R x y ↔ ¬R y x))
    (ho : ∀ x ∈ U, (((G.neighborFinset x ∩ U).filter (R x)).card : ℝ) ≤ d / L^10) :
    Weights G U (fun x y ↦ if R x y then L^5 else 1/L^5) (2*d/L^5) := by
  refine ⟨by positivity,fun x y ↦ by split <;> positivity,?_,?_⟩
  · intro x hx y hy he
    have hh := hr x hx y hy he
    by_cases h : R y x
    · simp [h,hh,hl.ne']
    · simp [h,hh,hl.ne']
  · intro x hx
    let S := G.neighborFinset x ∩ U
    have hs : (S.card : ℝ) ≤ d :=
      (Nat.cast_le.mpr (card_le_card inter_subset_left)).trans (hd x)
    calc
      _ ≤ ∑ y ∈ S, ((if R x y then L^5 else 0) + 1/L^5) := by
        refine sum_le_sum fun y _ ↦ ?_
        split
        · exact le_add_of_nonneg_right (by positivity)
        · simp
      _ = (S.filter (R x)).card * L^5 + S.card * (1/L^5) := by
        rw [sum_add_distrib,← sum_filter,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul]
      _ ≤ d/L^10 * L^5 + d * (1/L^5) :=
        add_le_add (mul_le_mul_of_nonneg_right (ho x hx) (by positivity))
          (mul_le_mul_of_nonneg_right hs (by positivity))
      _ = _ := by field_simp; ring

noncomputable def fullThrough (G : SimpleGraph V) (x : V) (s g m : ℕ) :=
  univ.filter fun p : Record V ↦ x ∈ p.1 ∧ (∃ v, FullWitness G v s g p.1 p.2) ∧ p.2.card = m

theorem count_full_witness {d L : ℝ} (hd : 0 ≤ d) (hl : 4 ≤ L)
    (hdeg : ∀ y, (G.degree y : ℝ) ≤ d)
    (R : V → V → Prop)
    (hr : ∀ a ∈ Body.ball G x (2*g), ∀ b ∈ Body.ball G x (2*g), G.Adj a b → (R a b ↔ ¬R b a))
    (ho : ∀ a ∈ Body.ball G x (2*g),
      (((G.neighborFinset a ∩ Body.ball G x (2*g)).filter (R a)).card : ℝ) ≤ d / L^10)
    (s m : ℕ) :
    ((fullThrough G x s g m).card : ℝ) ≤ ((m : ℝ)+1)^(3*s) * (d / L^4)^m := by
  have hp : 0 < L := by linarith
  have hw := oriented_weights hp hdeg hd R hr ho
  have sub : fullThrough G x s g m ⊆ ((through G x s g).filter fun r ↦ r.2.card = m) := by
    intro p he
    obtain ⟨_,hx,⟨v,hv⟩,hm⟩ := mem_filter.mp he
    exact mem_filter.mpr ⟨mem_through.mpr ⟨hx,v,hv.relax⟩,hm⟩
  apply le_trans (Nat.cast_le.mpr (card_le_card (sub.trans through_records)))
  apply le_trans (hw.count x s m)
  have he : 2 * (2*d/L^5) ≤ d/L^4 := by
    field_simp
    nlinarith
  gcongr

end LinearArboricity.Potential
