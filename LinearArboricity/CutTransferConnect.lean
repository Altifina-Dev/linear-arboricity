import LinearArboricity.CutTransferBurden

/-! Simultaneous disjoint connections with either of two prescribed layer sequences. -/

open Finset Real
open scoped Classical

namespace LinearArboricity.Cut

variable {U I : Type*} [Fintype I] {W : U → U → ℝ} {S T : Finset U}
    {A B : List (Finset U)} {ζ b : ℝ} {n : ℕ} {D : Finset (Finset U)} {x y : I → U}

structure Admissible (D : Finset (Finset U)) (ζ : ℝ) (A : List (Finset U)) : Prop where
  rows : ∀ S ∈ A, S ∈ D
  lower : ⌈ζ^3⌉₊ ≤ A.length+1
  upper : A.length ≤ ⌈ζ^3⌉₊
  distinct : A.Pairwise Disjoint

omit [Fintype I] in
theorem visits_nonneg (hw : ∀ u v, 0 ≤ W u v) (A : List (Finset U)) (x y z : U) :
    0 ≤ visits W A x y z / links W A x y := by
  refine div_nonneg (sum_nonneg fun p _ ↦ mul_nonneg (mass_nonneg hw _ _ p) ?_)
    (links_nonneg hw _ _ _)
  split <;> norm_num

theorem Layers.burden (d : Layers W ζ n D) (h : Mixing ζ) (hn : (n : ℝ) ≤ exp ζ)
    (hb : 0 ≤ b) (hx : ∀ z, ∑ i, W (x i) z ≤ b) (hy : ∀ z, ∑ i, W z (y i) ≤ b)
    (ha : Admissible D ζ A) (hc : Admissible D ζ B)
    (L : I → List (Finset U)) (hl : ∀ i, L i = A ∨ L i = B) (z : U) :
    ∑ i, Collision.load (fun j ↦ law W (L j) (x j) (y j))
      (fun _ p ↦ p.val.toFinset) i z ≤ 8*b := by
  let F (i) (A : List (Finset U)) :=
    visits W A (x i) (y i) z / links W A (x i) (y i)
  have he (i) : F i (L i) ≤ F i A + F i B := by
    rcases hl i with hL | hL
    · rw [hL]
      exact le_add_of_nonneg_right (visits_nonneg d.nonneg _ _ _ _)
    · rw [hL]
      exact le_add_of_nonneg_left (visits_nonneg d.nonneg _ _ _ _)
  simp_rw [visits_ratio W L x y]
  refine le_trans (sum_le_sum (fun i _ ↦ he i)) ?_
  rw [sum_add_distrib]
  exact (add_le_add (d.visit_sum h hn hb hx hy ha.rows ha.lower ha.upper ha.distinct z)
    (d.visit_sum h hn hb hx hy hc.rows hc.lower hc.upper hc.distinct z)).trans_eq (by ring)

theorem Layers.connect [Fintype U] (d : Layers W ζ n D) (h : Mixing ζ)
    (hn : (n : ℝ) ≤ exp ζ) (hb : 0 ≤ b) (hs : (⌈ζ^3⌉₊ : ℝ)*(8*b) ≤ 1/16)
    (hx : ∀ z, ∑ i, W (x i) z ≤ b) (hy : ∀ z, ∑ i, W z (y i) ≤ b)
    (ha : Admissible D ζ A) (hc : Admissible D ζ B)
    (L : I → List (Finset U)) (hl : ∀ i, L i = A ∨ L i = B)
    {E : U → U → Prop} (hedge : ∀ u v, 0 < W u v → E u v) :
    ∃ P : I → List U, (∀ i, P i ∈ routes (L i) ∧ (P i).Nodup ∧
        (x i :: (P i ++ [y i])).IsChain E) ∧
      ∀ i j, i ≠ j → Disjoint (P i).toFinset (P j).toFinset := by
  let p : ∀ i, (routes (L i)) → ℝ := fun i ↦ law W (L i) (x i) (y i)
  have he (i) : Admissible D ζ (L i) := (hl i).elim (fun h ↦ h.symm ▸ ha) (fun h ↦ h.symm ▸ hc)
  have hp (i) := d.link_pos h hn (he i).rows (he i).lower (he i).upper (x i) (y i)
  have h₀ (i) (a : routes (L i)) : 0 ≤ p i a :=
    div_nonneg (mass_nonneg d.nonneg _ _ _) (hp i).le
  have h₁ (i) : ∑ a, p i a = 1 := law_sum (hp i)
  have h₂ (i) (a : routes (L i)) : (a.val.toFinset.card : ℝ) ≤ ⌈ζ^3⌉₊ :=
    Nat.cast_le.mpr (a.val.toFinset_card_le.trans ((route_length a.property).le.trans (he i).upper))
  have hw := Collision.choose_disjoint (U := U) (I := I)
    (A := fun i ↦ ↥(routes (L i))) (p := p) (S := fun i (a : routes (L i)) ↦ a.val.toFinset)
    (b := 8*b) (k := (⌈ζ^3⌉₊ : ℝ)) h₀ h₁ (by positivity) h₂
    (d.burden h hn hb hx hy ha hc L hl) hs
  obtain ⟨P, hP, hQ⟩ := hw
  refine ⟨fun i ↦ (P i).val, fun i ↦ ⟨(P i).property, route_nodup (P i).property
    (he i).distinct, ?_⟩, hQ⟩
  have hh := hP i
  change 0 < mass W (x i) (y i) (P i).val / links W (L i) (x i) (y i) at hh
  rw [lt_div_iff₀ (hp i), zero_mul] at hh
  exact mass_positive hedge d.nonneg hh

end LinearArboricity.Cut
