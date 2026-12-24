import LinearArboricity.DensePlacement

/-! Intersections of halves in a fixed physical layer, viewed in the
coordinates of the first batch and translated back to vertices. -/

open scoped Classical
open Finset

namespace LinearArboricity.Dense.Template

universe u

variable {V : Type u} {U : Finset V} {q m n : ℕ} [NeZero n]

noncomputable def overlap (j j' : Batch) (k : Layer) (d d' : Bool) (ω : Placement n) : ℝ :=
  hits (half n d) (fun (ω : Placement n) a =>
    ω (j, some k) a ∈ (half n d').image (ω (j', some k))) ω

lemma test_halves (hw : m = 2 * n) {j j' : Batch} (hj : j' ≠ j) (k : Layer) (d d' : Bool) :
    Fourth (overlap (n := n) j j' k d d') ((m : ℝ) / 4) m := by
  let R := fun (ω : Placement n) (_ z : Label n) => z ∈ (half n d').image (ω (j', some k))
  have he : Fintype.card (Label n) = m := label_card.trans hw.symm
  have hh := unary (j, some k) R (A := half n d) (x := id) Function.injective_id.injOn
    (by
      intro ω i j₁ a z
      simp only [R, exchange_other (by simp [hj] : (j', some k) ≠ ((j, some k) : Slot))])
    (D := n) (by
      intro ω a _
      have h : (univ.filter (R ω a)) = (half n d').image (ω (j', some k)) := by
        ext z
        simp [R]
      rw [filter_congr_decidable _ (R ω a), h, card_image_of_injective _ (ω _).injective, half_card])
    (b := (m : ℝ) / 4)
    (by rw [half_card, he, hw]; push_cast; apply le_of_eq; ring)
    (by rw [he]; linarith only [Nat.cast_nonneg (α := ℝ) m])
  rw [he] at hh
  exact hh

noncomputable def Frame.halfSet (f : Frame U q n) (ω : Placement n) (j : Batch)
    (k : Layer) (d : Bool) : Finset V :=
  (half n d).image (f.vertex ω j k)

lemma Frame.overlap_card (f : Frame U q n) (ω : Placement n) (j j' : Batch)
    (k : Layer) (d d' : Bool) :
    ((f.halfSet ω j k d ∩ f.halfSet ω j' k d').card : ℝ) = overlap j j' k d d' ω := by
  let A := (half n d).filter fun a => ω (j, some k) a ∈ (half n d').image (ω (j', some k))
  have hh : f.halfSet ω j k d ∩ f.halfSet ω j' k d' = A.image (f.vertex ω j k) := by
    ext x
    simp only [Frame.halfSet, mem_inter, mem_image, A, mem_filter]
    constructor
    · rintro ⟨⟨a, ha, rfl⟩, ⟨b, hb, he⟩⟩
      exact ⟨a, ⟨ha, b, hb, f.place_inj k he⟩, rfl⟩
    · rintro ⟨a, ⟨ha, b, hb, he⟩, rfl⟩
      exact ⟨⟨a, ha, rfl⟩, b, hb, congrArg (f.place k) he⟩
  rw [hh, card_image_of_injective _ (f.vertex_inj ω j k)]
  unfold A overlap hits
  congr 2
  exact (filter_congr_decidable _ _ _).symm

lemma overlap_add (j j' : Batch) (k : Layer) (d d' : Bool) (ω : Placement n) :
    overlap j j' k d d' ω + overlap j j' k d (!d') ω = n := by
  let R := fun a => ((ω (j', some k)).symm (ω (j, some k) a)).1 = d'
  have he (h : Bool) : overlap j j' k d h ω =
      (((half n d).filter fun a => ((ω (j', some k)).symm (ω (j, some k) a)).1 = h).card : ℝ) := by
    unfold overlap hits
    congr 2
    ext a
    rw [filter_congr_decidable]
    simp only [mem_filter, mem_image, half_mem]
    refine and_congr_right (fun _ => ?_)
    constructor
    · rintro ⟨b, hb, he⟩
      rw [← he, Equiv.symm_apply_apply, hb]
    · intro h
      exact ⟨_, h, Equiv.apply_symm_apply _ _⟩
  have hn : ((half n d).filter fun a => ((ω (j', some k)).symm (ω (j, some k) a)).1 = !d') =
      (half n d).filter (fun a => ¬ R a) := by
    apply filter_congr
    intro a _
    unfold R
    cases ((ω (j', some k)).symm (ω (j, some k) a)).1 <;> cases d' <;> simp
  rw [he d', he (!d'), hn, ← Nat.cast_add, filter_card_add_filter_neg_card_eq_card R, half_card]

end LinearArboricity.Dense.Template
