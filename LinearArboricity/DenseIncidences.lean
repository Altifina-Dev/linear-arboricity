import LinearArboricity.DenseMatching

/-! Assign the residual incidences at an exceptional vertex by a bijection. -/

open scoped Classical
open Finset

namespace LinearArboricity.Dense

universe u

variable {V : Type u} {q m : ℕ} {R : Finset V}

lemma assign_incidences (r : Fin q → ℕ) (B : Fin q → Finset V)
    (hq : 0 < q) (hr : ∑ i, r i = R.card) (hs : ∀ i, r i ≤ 2)
    (hbig : 7 * m < R.card) (hrow : ∀ i, (B i).card ≤ 3 * m)
    (hcol : ∀ y ∈ R, load B (fun _ => ∅) y ≤ 2 * m) :
    ∃ c : V → Fin q, (∀ i, (R.filter (fun y => c y = i)).card = r i) ∧
      ∀ y ∈ R, y ∉ B (c y) := by
  let valid := fun (a : Σ i, Fin (r i)) (y : R) => y.val ∉ B a.1
  have hn : Fintype.card (Σ i, Fin (r i)) = R.card := by simp [Fintype.card_sigma, hr]
  have hbad : ∀ a y, (∑ z, if valid a z then 0 else 1) +
      (∑ b, if valid b y then 0 else 1) < Fintype.card (Σ i, Fin (r i)) := by
    intro a y
    have h1 : (∑ z, if valid a z then 0 else 1 : ℕ) ≤ 3 * m := by
      have hh : (∑ z, if valid a z then 0 else 1 : ℕ) =
          ∑ z ∈ R, (if z ∈ B a.1 then 1 else 0 : ℕ) := by
        rw [← sum_attach R]
        simp [valid]
      rw [hh, ← sum_filter]
      simp only [sum_const, smul_eq_mul, mul_one]
      exact (card_le_card fun _ h => (mem_filter.mp h).2).trans (hrow _)
    have h2 : (∑ b, if valid b y then 0 else 1 : ℕ) ≤ 2 * load B (fun _ => ∅) y := by
      unfold valid load
      rw [Fintype.sum_sigma, mul_sum]
      refine sum_le_sum fun i _ => ?_
      change (∑ _ : Fin (r i), if y.val ∉ B i then 0 else 1 : ℕ) ≤ _
      by_cases h : y.val ∈ B i
      · simpa [h] using hs i
      · simp [h]
    have := hcol y y.property
    omega

  obtain ⟨e, he⟩ := dense_assignment valid (hn.trans (Fintype.card_coe R).symm) hbad
  let c := fun y => if hy : y ∈ R then (e.symm ⟨y, hy⟩).1 else ⟨0, hq⟩
  have hc (a : Σ i, Fin (r i)) : c (e a).val = a.1 := by simp [c, (e a).property]
  refine ⟨c, fun i => ?_, fun y hy => ?_⟩
  · have hinj : Function.Injective (fun j : Fin (r i) => (e ⟨i, j⟩).val) := by
      intro j k hjk
      exact Sigma.mk.inj_iff.mp (e.injective (Subtype.ext hjk)) |>.2 |> eq_of_heq
    have hset : R.filter (fun y => c y = i) =
        univ.image (fun j : Fin (r i) => (e ⟨i, j⟩).val) := by
      ext y
      constructor
      · intro hy
        obtain ⟨hyr, hyi⟩ := mem_filter.mp hy
        obtain ⟨⟨j, k⟩, hj⟩ := e.surjective ⟨y, hyr⟩
        have hji : j = i := by
          have hh := hc ⟨j, k⟩
          rw [hj] at hh
          exact hh.symm.trans hyi
        subst j
        exact mem_image.mpr ⟨k, mem_univ _, congrArg Subtype.val hj⟩
      · intro hy
        obtain ⟨j, _, rfl⟩ := mem_image.mp hy
        exact mem_filter.mpr ⟨(e ⟨i, j⟩).property, hc ⟨i, j⟩⟩
    rw [hset, card_image_of_injective _ hinj, card_univ, Fintype.card_fin]
  · obtain ⟨a, ha⟩ := e.surjective ⟨y, hy⟩
    have hh := hc a
    have ht := he a
    unfold valid at ht
    rw [ha] at hh ht
    exact hh.symm ▸ ht

end LinearArboricity.Dense
