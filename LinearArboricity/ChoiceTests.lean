import LinearArboricity.ChoiceConcentrate

/-! A row counts successful tests, each involving a few random inputs. -/

open scoped Classical
open Finset Real

namespace LinearArboricity.Sampling

open LocalLemma

variable {J A K : Type*}

noncomputable def tests (B : Finset K) (P : (J → A) → K → Prop) (x : J → A) : ℝ :=
  (B.filter (P x)).card

theorem tests_mean [Fintype J] [Fintype A] (w : (J → A) → ℝ)
    (B : Finset K) (P : (J → A) → K → Prop) (p : ℝ)
    (hp : ∀ e ∈ B, mean w (fun z ↦ if P z e then 1 else 0) = p) :
    mean w (tests B P) = B.card * p := by
  have he (z) : tests B P z = ∑ e ∈ B, if P z e then (1 : ℝ) else 0 := by
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
    rfl
  unfold mean
  simp only [he, mul_sum]
  rw [sum_comm, ← nsmul_eq_mul, ← sum_const]
  exact sum_congr rfl hp

theorem tests_reads (B : Finset K) (P : (J → A) → K → Prop) (S : Finset J)
    (hp : ∀ x y, (∀ j ∈ S, x j = y j) → ∀ e ∈ B, P x e ↔ P y e) :
    Reads (tests B P) S := by
  intro x y he
  unfold tests
  rw [filter_congr (hp x y he)]

theorem tests_changes (B : Finset K) (P : (J → A) → K → Prop) (S : Finset J)
    (R : J → Finset K) (k : ℕ) (hk : ∀ j, (R j).card ≤ k)
    (hp : ∀ j, ∀ x y, (∀ i, i ≠ j → x i = y i) → ∀ e ∈ B, e ∉ R j → (P x e ↔ P y e)) :
    Changes (tests B P) S (fun _ ↦ k) := by
  intro j _ x y he
  have hu (z t : J → A) (he : ∀ i, i ≠ j → z i = t i) :
      tests B P z ≤ tests B P t + k := by
    have hs : B.filter (P z) ⊆ B.filter (P t) ∪ R j := by
      intro e hh
      obtain ⟨hb, ha⟩ := mem_filter.mp hh
      by_cases hr : e ∈ R j
      · exact mem_union_right _ hr
      · exact mem_union_left _ (mem_filter.mpr ⟨hb, (hp j z t he e hb hr).mp ha⟩)
    unfold tests
    exact_mod_cast (card_le_card hs).trans
      ((card_union_le _ _).trans (Nat.add_le_add_left (hk j) _))
  rw [abs_le]
  exact ⟨by linarith only [hu y x (fun i hi ↦ (he i hi).symm)], by linarith only [hu x y he]⟩

end LinearArboricity.Sampling
