import LinearArboricity.WalkMass

/-! The final step after transfer. We charge a directed traversal to the
movable edge it uses. Both directions will carry the same edge label. -/

open Finset
open scoped Classical

namespace LinearArboricity.Diffusion

universe u

variable {V : Type u} [Fintype V] {T R : V → V → ℝ} {a b d δ : ℝ} {m n : ℕ}

variable {h : V → ℝ} {x : V} {U : Finset V}

theorem steps_one (T : V → V → ℝ) (x y : V) : steps T 1 x y = T x y := by
  simp [steps]

theorem steps_last (T : V → V → ℝ) (n : ℕ) (x y : V) :
    steps T (n+1) x y = ∑ z, steps T n x z * T z y := by
  rw [steps_add]
  simp only [steps_one]

theorem Chain.blocked (c : Chain T h) (hb : 0 ≤ b) (hu : ∀ z, ∑ y ∈ U, T z y ≤ b)
    (hn : 0 < n) (x : V) : ∑ y ∈ U, steps T n x y ≤ b := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  simp_rw [steps_last]
  rw [sum_comm]
  apply le_trans (b := ∑ z, steps T k x z * b)
  · apply sum_le_sum
    intro z _
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (hu z) (steps_pos c.nonneg _ _ _)
  rw [← sum_mul]
  exact mul_le_of_le_one_left hb (c.power k x)

variable {J : Type*} [Fintype J]

noncomputable def charge (T : V → V → ℝ) (n : ℕ) (x : V)
    (L : V → V → Option J) (e : J) :=
  ∑ z, ∑ y, if L z y = some e then steps T n x z * T z y else 0

def moved (B : Finset J) (e : Option J) := ∃ j ∈ B, e = some j

omit [Fintype J] in
theorem charge_sum (T : V → V → ℝ) (n : ℕ) (x : V)
    (L : V → V → Option J) (B : Finset J) :
    ∑ e ∈ B, charge T n x L e =
      ∑ z, ∑ y, if moved B (L z y) then steps T n x z * T z y else 0 := by
  unfold charge
  rw [sum_comm]
  apply sum_congr rfl
  intro z _
  rw [sum_comm]
  apply sum_congr rfl
  intro y _
  cases L z y with
  | none => simp [moved]
  | some e => simp [moved]

omit [Fintype J] in
theorem charge_pos (c : Chain T h) (n : ℕ) (x : V)
    (L : V → V → Option J) (e : J) : 0 ≤ charge T n x L e := by
  apply sum_nonneg
  intro z _
  apply sum_nonneg
  intro y _
  split
  · exact mul_nonneg (steps_pos c.nonneg _ _ _) (c.nonneg _ _)
  · exact le_rfl

end LinearArboricity.Diffusion
