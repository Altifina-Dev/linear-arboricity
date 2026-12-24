import LinearArboricity.CutTransferMeeting

/-! Weighted paths with each intermediate vertex in its designated layer. -/

open Finset
open scoped Classical

namespace LinearArboricity.Cut

variable {U : Type*} {W : U → U → ℝ} {S T : Finset U} {A B : List (Finset U)}

noncomputable def links (W : U → U → ℝ) : List (Finset U) → U → U → ℝ
  | [], x, y => W x y
  | S :: A, x, y => ∑ z ∈ S, W x z * links W A z y

theorem links_split (W : U → U → ℝ) (A B : List (Finset U)) (T : Finset U) (x y : U) :
    links W (A ++ T :: B) x y = ∑ z ∈ T, links W A x z * links W B z y := by
  induction A generalizing x with
  | nil => simp [links]
  | cons S A ih =>
    rw [List.cons_append, links]
    simp only [ih, mul_sum, links, sum_mul]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ (mul_assoc _ _ _).symm

theorem links_reverse (W : U → U → ℝ) (A : List (Finset U)) (x y : U) :
    links (transpose W) A.reverse y x = links W A x y := by
  induction A generalizing x with
  | nil => rfl
  | cons S A ih =>
    rw [List.reverse_cons, links_split, links]
    refine sum_congr rfl fun z _ ↦ ?_
    rw [ih, links]
    exact mul_comm _ _

theorem links_nonneg (hw : ∀ x y, 0 ≤ W x y) (A : List (Finset U)) (x y : U) :
    0 ≤ links W A x y := by
  induction A generalizing x with
  | nil => exact hw _ _
  | cons S A ih =>
    rw [links]
    exact sum_nonneg fun _ _ ↦ mul_nonneg (hw _ _) (ih _)

noncomputable def part (W : U → U → ℝ) (S T : Finset U) (u : S) (v : T) := W u v

theorem links_flow (W : U → U → ℝ) (A : List (Finset U)) (S T : Finset U) (x : U) :
    (fun z : T ↦ links W (A ++ [S]) x z) =
      flow (part W S T) (fun u : S ↦ links W A x u) := by
  funext z
  rw [links_split, ← sum_attach]
  refine sum_congr rfl fun u _ ↦ ?_
  rw [links]
  exact mul_comm _ _

structure Layers (W : U → U → ℝ) (ζ : ℝ) (n : ℕ) (D : Finset (Finset U)) : Prop where
  size : 0 < n
  order : ∀ T ∈ D, T.card = n
  nonneg : ∀ u v, 0 ≤ W u v
  out : ∀ T ∈ D, ∀ u, |(∑ v ∈ T, W u v) - 1| ≤ 2*(1/ζ^4)
  incoming : ∀ T ∈ D, ∀ v, |(∑ u ∈ T, W u v) - 1| ≤ 2*(1/ζ^4)
  cuts : ∀ S ∈ D, ∀ T ∈ D,
    Expands (part W S T) (unitSide S) (unitSide T) (rate ζ)

namespace Layers

variable {ζ : ℝ} {n : ℕ} {D : Finset (Finset U)} (d : Layers W ζ n D)
include d

theorem swap : Layers (transpose W) ζ n D :=
  ⟨d.size, d.order, fun u v ↦ d.nonneg v u, d.incoming, d.out,
    fun S hS T hT ↦ (d.cuts T hT S hS).swap⟩

theorem left (S : Finset U) (hT : T ∈ D) :
    Close (part W S T) (unitSide S) (unitSide T) (2*(1/ζ^4)) := by
  intro u
  have hh := abs_le.mp (d.out T hT u)
  have he : level (part W S T) (unitSide T) univ u = ∑ v ∈ T, W u v := by
    rw [← sum_attach]
    exact sum_congr rfl fun v _ ↦ mul_one _
  change _ ≤ level _ _ _ u ∧ level _ _ _ u ≤ _
  rw [he]
  exact ⟨by linarith only [hh.1], by linarith only [hh.2]⟩

theorem balanced (hS : S ∈ D) (hT : T ∈ D) :
    Balanced (part W S T) (unitSide S) (unitSide T) (2*(1/ζ^4)) :=
  ⟨d.left S hT, d.swap.left T hS⟩

theorem reaches (h : Mixing ζ) (x : U) (hA : ∀ S ∈ A, S ∈ D)
    (hk : A.length ≤ ⌈ζ^3⌉₊) (hT : T ∈ D) :
    Profile ζ A.length (fun u : T ↦ links W A x u) := by
  induction A using List.reverseRecOn generalizing T with
  | nil =>
    apply Profile.start (U := T) (f := fun u : T ↦ W x u) h (fun u ↦ d.nonneg x u)
    have hh := d.out T hT x
    rw [← sum_attach] at hh
    exact hh
  | append_singleton A S ih =>
    have hS := hA S (by simp)
    rw [List.length_append, List.length_singleton] at hk
    have hc : Fintype.card S = n := by simpa using d.order S hS
    have ht : Fintype.card T = n := by simpa using d.order T hT
    haveI : Nonempty S := Fintype.card_pos_iff.mp (hc.symm ▸ d.size)
    have hh := ih (fun Z hZ ↦ hA Z (by simp [hZ])) (by omega) hS
    rw [List.length_append, List.length_singleton, links_flow W A S T x]
    exact hh.step h hk (hc.trans ht.symm) (fun u v ↦ d.nonneg _ _)
      (d.balanced hS hT) (d.cuts S hS T hT)

end Layers
end LinearArboricity.Cut
