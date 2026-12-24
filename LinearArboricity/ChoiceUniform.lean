import LinearArboricity.ChoiceProduct

/-! Uniform independent orientations and ranks, encoded by a finite state. -/

open scoped Classical
open Finset Real

namespace LinearArboricity.Cycles.Ranks

open Sampling LocalLemma

abbrev State (r : ℕ) := Fin r × Bool

def ht {r : ℕ} (s : State r) : ℕ := 2 * s.1.val + if s.2 then 1 else 0

def Next {r : ℕ} (s t : State r) : Prop :=
  ht s % 2 = 1 ∧ ht t = ht s + 1 ∨ ht t % 2 = 1 ∧ ht s = ht t + 1

noncomputable def mass (r : ℕ) (_ : State r) : ℝ := 1 / (2 * r)

variable {r : ℕ} {J : Type*} [Fintype J]

theorem mass_sum (hr : 0 < r) : ∑ s, mass r s = 1 := by
  have hp : (0 : ℝ) < r := by exact_mod_cast hr
  simp [mass, State]
  field_simp

theorem height_inj : Function.Injective (ht (r := r)) := by
  rintro ⟨i, b⟩ ⟨j, c⟩ h
  cases b <;> cases c <;> simp [ht] at h ⊢ <;> omega

theorem next_unique {s t u : State r} (ht' : Next s t) (hu : Next s u) : t = u := by
  apply height_inj
  unfold Next at ht' hu
  omega

theorem next_symm {s t : State r} : Next s t ↔ Next t s := or_comm

theorem mean_pair {A : Type*} [Fintype A] {p : J → A → ℝ} (hs : ∀ j, ∑ b, p j b = 1)
    {i j : J} (hij : i ≠ j) (f : A → A → ℝ) :
    mean (weight p) (fun x ↦ f (x i) (x j)) = mean (p i) (fun a ↦ mean (p j) (f a)) := by
  rw [← mean_mix hs {j} (fun x ↦ f (x i) (x j))]
  have he (x : J → A) : mean (weight p) (fun y ↦ f (mix {j} x y i) (mix {j} x y j)) =
      mean (p j) (f (x i)) := by
    simp only [mix, mem_singleton, hij, if_false, if_true]
    exact mean_coordinate hs _ _
  simp_rw [he]
  exact mean_coordinate hs i (fun a ↦ mean (p j) (f a))

theorem mass_perm (σ : Equiv.Perm (State r)) (f : State r → ℝ) :
    mean (mass r) (fun s ↦ f (σ s)) = mean (mass r) f :=
  Equiv.sum_comp σ (fun s ↦ 1 / (2 * r) * f s)

theorem mean_one_state (hr : 0 < r) (i : J) (σ : Equiv.Perm (State r)) (s : State r) :
    mean (weight (fun _ : J ↦ mass r)) (fun x ↦ if σ (x i) = s then 1 else 0) = 1 / (2 * r) := by
  rw [mean_coordinate (fun _ ↦ mass_sum hr) i (fun t ↦ if σ t = s then 1 else 0),
    mass_perm σ (fun t ↦ if t = s then 1 else 0)]
  simp [mean, mass]

end LinearArboricity.Cycles.Ranks
