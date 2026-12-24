import LinearArboricity.ChoiceMark
import LinearArboricity.ChoiceTests

/-! Locality and coordinate changes of the surviving degree. -/

open scoped Classical
open Finset

namespace LinearArboricity.Cycles.Nibble

open Sampling

universe u

variable {W J Z : Type u} [Fintype Z] {E : J → Finset W} {A : Finset J}
    {k : ℕ} {F : Z → Finset W} {link : J ↪ Z} {x : W}

noncomputable def vicinity (F : Z → Finset W) (x : W) :=
  region F ((trialsAt F x).biUnion F)

theorem mem_vicinity {i : Z} : i ∈ vicinity F x ↔ ∃ j, x ∈ F j ∧ ∃ y ∈ F j, y ∈ F i := by
  simp only [vicinity, mem_region, mem_biUnion, mem_trialsAt]
  grind

theorem Trials.near (a : Trials E A k F link) (x : W) :
    (vicinity F x).card ≤ 3 * k^2 := by
  have he : ((trialsAt F x).biUnion F).card ≤ k * 3 := by
    refine card_biUnion_le.trans ((sum_le_sum fun i _ ↦ a.size i).trans ?_)
    rw [sum_const, smul_eq_mul, a.regular]
  exact (a.region_bound _).trans ((Nat.mul_le_mul_right _ he).trans_eq (by ring))

theorem Trials.near_column [Fintype W] (a : Trials E A k F link) (i : Z) :
    (univ.filter fun x ↦ i ∈ vicinity F x).card ≤ 9 * k := by
  have hs : (univ.filter fun x ↦ i ∈ vicinity F x) ⊆ (region F (F i)).biUnion F := by
    intro x hx
    obtain ⟨j, hx, y, hy, hi⟩ := mem_vicinity.mp (mem_filter.mp hx).2
    exact mem_biUnion.mpr ⟨j, mem_region.mpr ⟨y, hi, hy⟩, hx⟩
  refine (card_le_card hs).trans (card_biUnion_le.trans
    ((sum_le_sum fun j _ ↦ a.size j).trans ?_))
  rw [sum_const, smul_eq_mul]
  have h := (a.region_bound (F i)).trans (Nat.mul_le_mul_right _ (a.size i))
  omega

theorem Trials.vicinity_region (a : Trials E A k F link) {j : J}
    (hj : j ∈ A) (hx : x ∈ E j) : region F (E j) ⊆ vicinity F x := by
  intro i hi
  rw [← a.same _ hj] at hi hx
  obtain ⟨y, hy, hi⟩ := mem_region.mp hi
  exact mem_vicinity.mpr ⟨link j, hx, y, hy, hi⟩

noncomputable def estimate (E : J → Finset W) (F : Z → Finset W) (A : Finset J) (x : W) :=
  tests (A.filter fun j ↦ x ∈ E j) (Preserve E F x)

theorem Trials.estimate_reads (a : Trials E A k F link) (x : W) :
    Reads (estimate E F A x) (vicinity F x) := by
  refine tests_reads _ _ _ ?_
  intro z z' he j hj
  obtain ⟨hj, hx⟩ := mem_filter.mp hj
  unfold Preserve
  have ho (i) (hi : i ∈ region F ((E j).erase x)) : z i = z' i := by
    obtain ⟨y, hy, hi⟩ := mem_region.mp hi
    exact he i (a.vicinity_region hj hx
      (mem_region.mpr ⟨y, (mem_erase.mp hy).2, hi⟩))
  exact forall_congr' fun i ↦ forall_congr' fun hi ↦ by rw [ho i hi]

theorem Trials.estimate_changes (a : Trials E A k F link)
    (pair : ∀ x y, x ≠ y → (A.filter fun j ↦ x ∈ E j ∧ y ∈ E j).card ≤ 2) (x : W) :
    Changes (estimate E F A x) (vicinity F x) (fun _ ↦ 6) := by
  let R (i : Z) := ((F i).erase x).biUnion fun y ↦ A.filter fun j ↦ x ∈ E j ∧ y ∈ E j
  have hu (i) : (R i).card ≤ 6 := by
    refine card_biUnion_le.trans ((sum_le_sum fun y hy ↦ pair x y (mem_erase.mp hy).1.symm).trans ?_)
    rw [sum_const, smul_eq_mul]
    have h : ((F i).erase x).card ≤ 3 := card_erase_le.trans (a.size i)
    omega
  apply tests_changes _ _ _ R 6 hu
  intro i z z' he j hj hmiss
  have hn : i ∉ region F ((E j).erase x) := by
    intro h
    obtain ⟨y, hy, hi⟩ := mem_region.mp h
    obtain ⟨hx, hy⟩ := mem_erase.mp hy
    exact hmiss (mem_biUnion.mpr ⟨y, mem_erase.mpr ⟨hx, hi⟩, mem_filter.mpr
      ⟨(mem_filter.mp hj).1, (mem_filter.mp hj).2, hy⟩⟩)
  unfold Preserve
  exact forall_congr' fun j ↦ forall_congr' fun hj ↦ by rw [he j (fun h ↦ hn (h ▸ hj))]

end LinearArboricity.Cycles.Nibble
