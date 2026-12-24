import LinearArboricity.CutTransferRoutes
import LinearArboricity.CutTransferDisjoint

/-! Marginal weight at an internal vertex of a prescribed path. -/

open Finset
open scoped Classical

namespace LinearArboricity.Cut

variable {U : Type*} {W : U → U → ℝ} {S T : Finset U} {A B : List (Finset U)}
    {x y z : U}

noncomputable def visits (W : U → U → ℝ) (A : List (Finset U)) (x y z : U) :=
  ∑ p ∈ routes A, mass W x y p * (if z ∈ p then 1 else 0)

theorem visits_zero (W : U → U → ℝ) (x y : U) (hz : ∀ T ∈ A, z ∉ T) :
    visits W A x y z = 0 := by
  refine sum_eq_zero fun p hp ↦ ?_
  have h : z ∉ p := fun h ↦ by
    obtain ⟨T, ht, hu⟩ := route_vertex hp h
    exact hz T ht hu
  rw [if_neg h, mul_zero]

theorem visits_head (W : U → U → ℝ) (S : Finset U) (A : List (Finset U)) (x y z : U) :
    visits W (S :: A) x y z =
      ∑ u ∈ S, W x u * (if z = u then links W A u y else visits W A u y z) := by
  rw [visits, route_sum]
  refine sum_congr rfl fun u _ ↦ ?_
  by_cases hu : z = u
  · rw [if_pos hu, ← mass_sum, mul_sum]
    exact sum_congr rfl fun _ _ ↦ by simp [hu, mass]
  · rw [if_neg hu, visits, mul_sum]
    exact sum_congr rfl fun _ _ ↦ by simp [hu, mass]

theorem visits_split (W : U → U → ℝ) (x y : U) (hz : z ∈ T)
    (hA : ∀ S ∈ A, z ∉ S) (hB : ∀ S ∈ B, z ∉ S) :
    visits W (A ++ T :: B) x y z = links W A x z * links W B z y := by
  induction A generalizing x with
  | nil =>
    rw [List.nil_append, visits_head, sum_eq_single z]
    · simp [links]
    · intro u _ hu
      rw [if_neg hu.symm, visits_zero W _ _ hB, mul_zero]
    · exact fun h ↦ False.elim (h hz)
  | cons S A ih =>
    rw [List.cons_append, visits_head, links, sum_mul]
    refine sum_congr rfl fun u hu ↦ ?_
    have h : z ≠ u := fun h ↦ hA S (by simp) (h ▸ hu)
    rw [if_neg h, ih u (fun V hV ↦ hA V (by simp [hV])), mul_assoc]

noncomputable def law (W : U → U → ℝ) (A : List (Finset U)) (x y : U)
    (p : routes A) := mass W x y p / links W A x y

theorem law_sum (h : 0 < links W A x y) : ∑ p, law W A x y p = 1 := by
  unfold law
  simp only [div_eq_mul_inv, ← sum_mul]
  change (∑ p ∈ (routes A).attach, mass W x y p.val) * _ = 1
  rw [sum_attach, mass_sum, mul_inv_cancel₀ h.ne']

theorem law_visits (W : U → U → ℝ) (A : List (Finset U)) (x y z : U) :
    LocalLemma.mean (law W A x y) (fun p ↦ if z ∈ p.val.toFinset then 1 else 0) =
      visits W A x y z / links W A x y := by
  rw [LocalLemma.mean, visits]
  conv_rhs => rw [← sum_attach]
  simp only [law, List.mem_toFinset, div_eq_mul_inv, sum_mul]
  exact sum_congr rfl fun _ _ ↦ mul_right_comm _ _ _

theorem visits_ratio {I : Type*} (W : U → U → ℝ) (A : I → List (Finset U)) (x y : I → U)
    (i : I) (z : U) :
    Collision.load (fun j ↦ law W (A j) (x j) (y j))
      (fun _ p ↦ p.val.toFinset) i z = visits W (A i) (x i) (y i) z / links W (A i) (x i) (y i) :=
  law_visits _ _ _ _ _

end LinearArboricity.Cut
