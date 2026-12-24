import LinearArboricity.ChoiceUniform

/-! Exact retention probability for a pair of different paths. -/

open scoped Classical
open Finset Real

namespace LinearArboricity.Cycles.Ranks

open Sampling LocalLemma

variable {r : ℕ} {J : Type*} [Fintype J]

private def pair (p : Fin (r-1) × Bool) : State r × State r :=
  let a : State r := (⟨p.1.val, by omega⟩, true)
  let b : State r := (⟨p.1.val + 1, by omega⟩, false)
  if p.2 then (a,b) else (b,a)

private theorem next_count (r : ℕ) :
    (univ.filter fun p : State r × State r ↦ Next p.1 p.2).card = 2 * (r-1) := by
  have he : (univ.filter fun p : State r × State r ↦ Next p.1 p.2).card =
      (univ : Finset (Fin (r-1) × Bool)).card := by
    symm
    refine card_bij (fun p _ ↦ pair p) ?_ ?_ ?_
    · rintro ⟨i, b⟩ _
      cases b <;> simp [pair, Next, ht] <;> omega
    · rintro ⟨i, b⟩ _ ⟨j, c⟩ _ h
      cases b <;> cases c <;> simp [pair, Fin.ext_iff] at h ⊢ <;> omega
    · rintro ⟨⟨i, b⟩, ⟨j, c⟩⟩ h
      cases b <;> cases c <;> simp [Next, ht] at h
      · exact ⟨(⟨j.val, by omega⟩, false), mem_univ _, by simp [pair, Fin.ext_iff]; omega⟩
      · exact ⟨(⟨i.val, by omega⟩, true), mem_univ _, by simp [pair, Fin.ext_iff]; omega⟩
      · omega
  rw [he]
  simp [mul_comm]

theorem next_mean (hr : 0 < r) :
    mean (mass r) (fun s ↦ mean (mass r) (fun t ↦ if Next s t then 1 else 0)) =
      (1 - 1 / r) / (2 * r) := by
  let f (z : State r × State r) : ℝ := if Next z.1 z.2 then 1 else 0
  have he : ∑ z, f z = 2 * ((r : ℝ) - 1) := by
    unfold f
    rw [← sum_filter, sum_const, next_count, nsmul_eq_mul, mul_one, Nat.cast_mul,
      Nat.cast_sub hr, Nat.cast_one, Nat.cast_ofNat]
  rw [Fintype.sum_prod_type] at he
  unfold mean mass
  simp only [← mul_sum]
  unfold f at he
  rw [he]
  have hp : (0 : ℝ) < r := by exact_mod_cast hr
  field_simp

theorem mean_adjacent_states (hr : 0 < r) {i j : J} (hij : i ≠ j)
    (σ τ : Equiv.Perm (State r)) :
    mean (weight (fun _ : J ↦ mass r))
      (fun x ↦ if Next (σ (x i)) (τ (x j)) then 1 else 0) = (1 - 1 / r) / (2 * r) := by
  let f (s t : State r) : ℝ := if Next s t then 1 else 0
  rw [mean_pair (fun _ ↦ mass_sum hr) hij (fun s t ↦ f (σ s) (τ t))]
  have he (s) : mean (mass r) (fun t ↦ f (σ s) (τ t)) = mean (mass r) (f (σ s)) :=
    mass_perm τ (f (σ s))
  simp_rw [he]
  rw [mass_perm σ (fun s ↦ mean (mass r) (f s))]
  exact next_mean hr

end LinearArboricity.Cycles.Ranks
