import LinearArboricity.CutTransferLinks

/-! The long-path weight estimate used in the connection argument. -/

open Finset Real
open scoped Classical

namespace LinearArboricity.Cut

variable {U : Type*} {W : U → U → ℝ} {S T : Finset U} {A B : List (Finset U)}
    {ζ : ℝ} {n : ℕ} {D : Finset (Finset U)}

private theorem divide {Z : Type*} {L : List Z} {k : ℕ} (hk : 3 < k)
    (h₁ : k ≤ 3 * (L.length + 1)) (h₂ : L.length ≤ k) :
    ∃ (A B : List Z) (z : Z), L = A ++ z :: B ∧
      A.length + 1 ≤ k ∧ B.length + 1 ≤ k ∧
      k ≤ 6 * (A.length+2) ∧ k ≤ 6 * (B.length+2) := by
  let i := L.length / 2
  have hi : i < L.length := by unfold i; omega
  have ht := List.take_append_drop i L
  have he : (L.take i).length = i := by rw [List.length_take, min_eq_left hi.le]
  cases h : L.drop i with
  | nil =>
    rw [h, List.append_nil] at ht
    exact False.elim (hi.ne (he.symm.trans (congrArg List.length ht)))
  | cons z B =>
    rw [h] at ht
    have hh := congrArg List.length ht
    rw [List.length_append, List.length_cons, he] at hh
    refine ⟨L.take i, B, z, ht.symm, ?_⟩
    rw [he]
    unfold i at *
    omega

private theorem half_steps {j : ℕ} (hk : ⌈ζ^3⌉₊ ≤ 6 * (j+2)) :
    ζ^3/6 - 2 ≤ j := by
  have hh : (⌈ζ^3⌉₊ : ℝ) ≤ 6*((j:ℝ)+2) := by exact_mod_cast hk
  linarith only [Nat.le_ceil (ζ^3), hh]

theorem Layers.long_paths (d : Layers W ζ n D) (h : Mixing ζ) (hn : (n : ℝ) ≤ exp ζ)
    (hA : ∀ S ∈ A, S ∈ D) (hl : ⌈ζ^3⌉₊ ≤ 3 * (A.length+1))
    (hu : A.length ≤ ⌈ζ^3⌉₊) (x y : U) :
    (1-1/√ζ) / n ≤ links W A x y ∧ links W A x y ≤ (1+1/√ζ) / n := by
  have hc : 3 < ⌈ζ^3⌉₊ := by
    refine Nat.lt_ceil.mpr ?_
    have h₁ : 1 ≤ ζ := by linarith only [h.base]
    norm_num
    linarith only [h.base, le_self_pow₀ h₁ (by decide : 3 ≠ 0)]
  obtain ⟨A, B, T, rfl, ha, hb, ha', hb'⟩ := divide hc hl hu
  have hT := hA T (by simp)
  have hc : Fintype.card T = n := by simpa using d.order T hT
  haveI : Nonempty T := Fintype.card_pos_iff.mp (hc.symm ▸ d.size)
  have p := d.reaches (A := A) h x (fun S hS ↦ hA S (by simp [hS])) (by omega) hT
  have q := d.swap.reaches (A := B.reverse) h y
    (fun S hS ↦ hA S (by simp [List.mem_reverse.mp hS]))
    (by rw [List.length_reverse]; omega) hT
  simp only [List.length_reverse, links_reverse] at q
  have hh := p.meeting q h (by rwa [hc]) ha hb (half_steps ha') (half_steps hb')
  rw [hc] at hh
  rw [links_split, ← sum_attach]
  exact hh

end LinearArboricity.Cut
