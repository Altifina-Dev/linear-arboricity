import LinearArboricity.ChoiceExpect
import LinearArboricity.ChoiceControl

/-! A controlled vertex is alive, covered by one isolated edge, or lost. -/

open scoped Classical
open Finset Real

namespace LinearArboricity.Cycles.Nibble

open Sampling LocalLemma

universe u

variable {W J Z : Type u} [Fintype Z] {E : J → Finset W} {A : Finset J}
    {k : ℕ} {F : Z → Finset W} {link : J ↪ Z} {h d ε : ℝ} {x : W}

theorem Trials.alive_prob (t : Trials E A k F link) (a : Rates h d ε k) (x : W) :
    prob (mark h k) (fun z ↦ Alive F z x) = exp (-1/h^2) := by
  unfold Alive
  rw [none_marked, t.regular, a.no_trial]

theorem Trials.isolated_prob (t : Trials E A k F link) (a : Rates h d ε k)
    {j : J} (hj : j ∈ A) (hx : x ∈ E j) :
    rate h k * exp (-3/h^2) ≤ prob (mark h k) (fun z ↦ Isolated E F link z j) := by
  have hi : link j ∈ region F (E j) := mem_region.mpr ⟨x, hx, by rw [t.same _ hj]; exact hx⟩
  have ht : (E j).card ≤ 3 := by rw [← t.same j hj]; exact t.size _
  unfold Isolated
  rw [only_marked _ _ _ hi]
  exact a.isolate (card_pos.mpr ⟨_, hi⟩) ((t.region_bound _).trans (Nat.mul_le_mul_right _ ht))

theorem Trials.covered_prob (t : Trials E A k F link) (a : Rates h d ε k) (x : W) :
    deg E A x * (rate h k * exp (-3/h^2)) ≤
      prob (mark h k) (fun z ↦ Covered E F link A z x) := by
  let S := A.filter fun j ↦ x ∈ E j
  have he (z) : (if Covered E F link A z x then 1 else 0 : ℝ) =
      tests S (Isolated E F link) z := by
    let B := S.filter (Isolated E F link z)
    have hc : B.Nonempty ↔ Covered E F link A z x := by
      simp only [B, S, Finset.Nonempty, mem_filter, Covered, and_assoc]
    have hu : B.card ≤ 1 := by
      apply card_le_one_iff.mpr
      intro i j hi hj
      obtain ⟨hi, hzi⟩ := mem_filter.mp hi
      obtain ⟨hj, hzj⟩ := mem_filter.mp hj
      obtain ⟨hi, hxi⟩ := mem_filter.mp hi
      obtain ⟨hj, hxj⟩ := mem_filter.mp hj
      exact by_contra fun hn ↦ disjoint_left.mp (t.selected z i (mem_select.mpr ⟨hi, hzi⟩)
        j (mem_select.mpr ⟨hj, hzj⟩) hn) hxi hxj
    change _ = (B.card : ℝ)
    rw [← hc]
    split
    · rename_i h
      rw [show B.card = 1 from le_antisymm hu (card_pos.mpr h), Nat.cast_one]
    · rename_i h
      rw [not_nonempty_iff_eq_empty.mp h, card_empty, Nat.cast_zero]
  have hb : (fun z ↦ @ite ℝ (Covered E F link A z x) (Classical.propDecidable _) 1 0) =
      tests S (Isolated E F link) := funext he
  unfold prob
  rw [hb, prob_tests]
  have hu := sum_le_sum (s := S) fun j hj ↦
    t.isolated_prob a (mem_filter.mp hj).1 (mem_filter.mp hj).2
  rw [sum_const, nsmul_eq_mul] at hu
  exact hu

theorem Trials.lost_prob (t : Trials E A k F link) (a : Rates h d ε k)
    (hx : (1 - ε) * d ≤ (deg E A x : ℝ)) :
    prob (mark h k) (fun z ↦ Lost E F link A z x) ≤ 4 / h^4 := by
  have he : (fun z ↦ @ite ℝ (Lost E F link A z x) (Classical.propDecidable _) 1 0) =
      (fun z ↦ (1 - @ite ℝ (Alive F z x) (Classical.propDecidable _) 1 0) -
        @ite ℝ (Covered E F link A z x) (Classical.propDecidable _) 1 0) := by
    funext z
    by_cases hc : Covered E F link A z x
    · simp [Lost, hc, t.covered_dead hc]
    · by_cases ha : Alive F z x <;> simp [Lost, hc, ha]
  have hu : prob (mark h k) (fun z ↦ Lost E F link A z x) =
      1 - prob (mark h k) (fun z ↦ Alive F z x) -
        prob (mark h k) (fun z ↦ Covered E F link A z x) := by
    unfold prob
    rw [he, mean_sub, mean_sub, mean_const (weight_sum (fun _ ↦ coin_sum _))]
  rw [hu, t.alive_prob a]
  exact (sub_le_sub_left (t.covered_prob a x) _).trans (a.lost_bound hx)

theorem Trials.alive_expectation (t : Trials E A k F link) (a : Rates h d ε k) (S : Finset W) :
    mean (weights Z h k) (tests S (check E F link A true)) = S.card * exp (-1/h^2) := by
  apply tests_mean
  intro x _
  exact t.alive_prob a x

theorem Trials.lost_expectation (t : Trials E A k F link) (a : Rates h d ε k) (S : Finset W)
    (hs : ∀ x ∈ S, (1 - ε) * d ≤ (deg E A x : ℝ)) :
    mean (weights Z h k) (tests S (check E F link A false)) ≤ S.card * (4/h^4) := by
  unfold weights
  rw [prob_tests, ← nsmul_eq_mul, ← sum_const]
  exact sum_le_sum fun x hx ↦ t.lost_prob a (hs x hx)

end LinearArboricity.Cycles.Nibble
