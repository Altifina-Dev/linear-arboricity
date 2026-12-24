import LinearArboricity.SparseCompletion
import LinearArboricity.Reservation
import LinearArboricity.Steps
import LinearArboricity.DenseTemplate

/-! Composition of the principal deductions in §§1–5 and the regularization
in §7. This file deliberately keeps the remaining inputs as propositions. -/

open Finset SimpleGraph Real
open scoped Classical

namespace LinearArboricity

universe u w

variable {V : Type u} [Fintype V] {W : Type w} [Fintype W]
    {A : Finset (Finset V)} {d q : ℕ} {θ ρ : ℝ}

omit [Fintype V] [Fintype W] in
theorem ExteriorFamily.map (ha : ExteriorFamily A d) (f : V ↪ W) :
    ExteriorFamily (A.image (Finset.map f)) d := by
  constructor
  · intro U hU
    obtain ⟨S, hS, rfl⟩ := mem_image.mp hU
    rw [card_map]
    exact ha.size S hS
  · intro v
    by_cases h : ∃ x, f x = v
    · obtain ⟨x, rfl⟩ := h
      have sub : ((A.image (Finset.map f)).filter fun U => f x ∈ U) ⊆
          (A.filter fun U => x ∈ U).image (Finset.map f) := by
        intro U hU
        obtain ⟨hi, hx⟩ := mem_filter.mp hU
        obtain ⟨S, hS, rfl⟩ := mem_image.mp hi
        exact mem_image.mpr ⟨S, mem_filter.mpr ⟨hS, by simpa using hx⟩, rfl⟩
      exact (card_le_card sub).trans (card_image_le.trans (ha.overlap x))
    · have he : ((A.image (Finset.map f)).filter fun U => v ∈ U) = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro U hU
        obtain ⟨hi, hx⟩ := mem_filter.mp hU
        obtain ⟨S, _, rfl⟩ := mem_image.mp hi
        obtain ⟨x, _, he⟩ := mem_map.mp hx
        exact h ⟨x, he⟩
      simp [he]

theorem Receiver.map_back (f : V ↪ W) {H : SimpleGraph W}
    (h : Receiver H (A.image (Finset.map f)) θ) (G : SimpleGraph V) :
    Receiver (restrictColor G f H) A θ := by
  apply receiver_restrict
  intro U hU
  have ha := h (U.map f) (mem_image_of_mem _ hU)
  rw [card_map, filter_map, card_map] at ha
  exact ha

namespace Cycles

/-- Single-edge special case of the list theorem in §4. -/
def ListTheorem : Prop :=
  ∀ α : ℝ, 0 < α → α < 1 → ∃ D : ℕ, ∀ b ≥ D,
    ∀ (V : Type u) [Fintype V] [Nonempty V], ChooseLists V b α

/-- The outstanding construction after §7, for regular input, no marked
edges and no further change to the vertex set. -/
def RegularConstruction : Prop :=
  ∀ θ ρ : ℝ, 0 < θ → θ < 1 / 10 → 0 < ρ → ρ < 1 / 10 →
    ∃ D : ℕ, ∀ k : ℕ, D ≤ 2 * k + 1 → ∀ {V : Type u} [Fintype V] [Nonempty V]
      (G : SimpleGraph V) (A : Finset (Finset V)), G.IsRegularOfDegree (2 * k + 1) →
      (∀ Y : Finset V, (Y.card : ℝ) ≤ (1 + θ) * ((2 * k + 1 : ℕ) : ℝ) →
        Cluster.Sparse G (2 * k + 1) (ρ / 2) Y) →
      ExteriorFamily A (2 * k + 1) →
      ∃ (F : Fin (k + 1) → SimpleGraph V) (r : Fin (k + 1)) (B M : SimpleGraph V)
        (n : ℕ) (L : Fin n → SimpleGraph V),
        Host G A (2 * k + 1) θ (Function.Embedding.refl V) G F r B M L

/-- The uniform large-degree formulation of v44 Theorem 2.1 with E₁ empty. -/
theorem exterior_of_lists_and_construction
    (hl : ListTheorem.{u}) (hc : RegularConstruction.{u}) : ExteriorColoringTheorem.{u} := by
  intro θ ρ ht ht' hr hr'
  obtain ⟨A, hA⟩ := hl (θ / 5) (by positivity) (by linarith)
  obtain ⟨B, hB⟩ := hc θ ρ ht ht' hr hr'
  obtain ⟨C, hC⟩ := Sampling.large_eventually ht
  obtain ⟨E, hE⟩ := exists_nat_gt (288 / ρ ^ 2)
  refine ⟨max (max A B) (max C E), ?_⟩
  intro k hk V fV nV G U hG hY hU
  obtain ⟨⟨ha, hb⟩, hcy, he⟩ := (max_le_iff.mp hk).imp max_le_iff.mp max_le_iff.mp
  have hd : 288 ≤ ρ ^ 2 * ((2 * k + 1 : ℕ) : ℝ) := by
    rw [mul_comm, ← div_le_iff₀ (sq_pos_of_pos hr)]
    exact hE.le.trans (by exact_mod_cast he)
  obtain ⟨W, fW, nW, H, hh, ⟨e⟩, hs⟩ := Completion.sparse_completion hG ht' hr hd hY
  have hu := hU.map e.toEmbedding
  obtain ⟨F, r, B₀, M, n, L, host⟩ := hB k hb H _ hh hs hu
  have scale := hC _ hcy
  obtain ⟨R, M', T, trim⟩ := host.reserve hu ht ht' scale
  obtain ⟨P, i, hP, hrec⟩ := host.open_cycles trim ht ht' scale.log_bound (hA _ ha W)
  have he' : G ≤ H.comap e.toEmbedding := fun _ _ h => e.map_rel_iff.mpr h
  exact ⟨_, i, hP.restrict e.toEmbedding he', hrec.map_back e.toEmbedding G⟩

end Cycles

/-- This is a reduction. Its three inputs have not been discharged here. -/
theorem conditional_main (templates : Dense.TemplateLayouts.{u})
    (lists : Cycles.ListTheorem.{u}) (construction : Cycles.RegularConstruction.{u}) :
    RegularEquality.{u} ∧ LargeMaximumDegree.{u} :=
  reduction_of_supporting_theorems (Cycles.exterior_of_lists_and_construction lists construction)
    (Dense.extension_of_templates templates)

end LinearArboricity
