import LinearArboricity.CutTestFailure

/-! The neighborhood of one path-intersection event has small total weight. -/

open Finset
open scoped Classical

namespace LinearArboricity.Cut.Collision

variable {I : Type*} [Fintype I]

noncomputable def incident (i : I) := (univ.image fun j ↦ (i,j)) ∪
  (univ.image fun j ↦ (j,i))

noncomputable def near (a : I × I) := incident a.1 ∪ incident a.2

noncomputable def reads (a : I × I) : Finset I := {a.1,a.2}

theorem mem_incident (a : I × I) (i : I) : a ∈ incident i ↔ a.1 = i ∨ a.2 = i := by
  rcases a with ⟨x,y⟩
  simp [incident, eq_comm]

theorem far (a b : I × I) (h : a ∉ near b) : Disjoint (reads a) (reads b) := by
  simp only [near, mem_union, mem_incident, not_or] at h
  refine disjoint_left.mpr fun i ha hb ↦ ?_
  simp only [reads, mem_insert, mem_singleton] at ha hb
  rcases ha with rfl | rfl <;> tauto

omit [Fintype I] in
theorem union_bound [DecidableEq I] {F : I → ℝ} (hf : ∀ i, 0 ≤ F i) (S T : Finset I) :
    ∑ i ∈ S ∪ T, F i ≤ (∑ i ∈ S, F i) + ∑ i ∈ T, F i := by
  rw [← sum_union_inter]
  exact le_add_of_nonneg_right (sum_nonneg fun _ _ ↦ hf _)

omit [Fintype I] in
theorem product_bound {F : I → ℝ} (hf : ∀ i, 0 ≤ F i) (hh : ∀ i, F i < 1)
    (S : Finset I) : 1 - (∑ i ∈ S, F i) ≤ ∏ i ∈ S, (1 - F i) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    rw [sum_insert hi, prod_insert hi]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr (hh i).le))
    linarith only [mul_nonneg (hf i) (sum_nonneg (s := S) (fun j _ ↦ hf j))]

theorem incident_bound {F : I × I → ℝ} (hf : ∀ a, 0 ≤ F a)
    (hs : ∀ i j, F (i,j) = F (j,i)) (hr : ∀ i, ∑ j, F (i,j) ≤ 1/8) (i : I) :
    ∑ a ∈ incident i, F a ≤ 1/4 := by
  unfold incident
  refine le_trans (union_bound hf _ _) ?_
  rw [sum_image (Function.Injective.injOn (fun a b h ↦ (Prod.mk.inj h).2)),
    sum_image (Function.Injective.injOn (fun a b h ↦ (Prod.mk.inj h).1))]
  have hh : ∑ j, F (j,i) ≤ 1/8 := (sum_congr rfl fun j _ ↦ hs j i).le.trans (hr _)
  linarith only [hr i, hh]

theorem near_bound {F : I × I → ℝ} (hf : ∀ a, 0 ≤ F a)
    (hs : ∀ i j, F (i,j) = F (j,i)) (hr : ∀ i, ∑ j, F (i,j) ≤ 1/8) (a : I × I) :
    ∑ b ∈ near a, F b ≤ 1/2 := by
  unfold near
  refine (union_bound hf _ _).trans ?_
  linarith only [incident_bound hf hs hr a.1, incident_bound hf hs hr a.2]

end LinearArboricity.Cut.Collision
