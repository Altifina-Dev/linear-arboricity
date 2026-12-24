import LinearArboricity.CoverSampling
import LinearArboricity.ReservationWeights

/-! Test sets and sparse dependence for the two sampling stages of §8.1. -/

open Finset Real
open scoped Classical

namespace LinearArboricity.Cover

universe u

variable {V : Type u} [Fintype V] {d : ℕ} {p : ℝ} {G : SimpleGraph V}
  {A : Finset (Finset V)} {J : Type*} [Fintype J]

structure Tested (A : Finset (Finset V)) (d : ℕ) : Prop where
  size : ∀ S ∈ A, S.card ≤ d ^ 3
  overlap : ∀ v, (A.filter fun S => v ∈ S).card ≤ 2 * d ^ 3

noncomputable def given (G : SimpleGraph V) (A : Finset (Finset V)) :=
  A ∪ univ.image fun v => G.neighborFinset v

lemma given_tested (hreg : G.IsRegularOfDegree d) (hd : 1 ≤ d) (ha : ExteriorFamily A d) :
    Tested (given G A) d := by
  have he : d ≤ d ^ 3 := by simpa using Nat.pow_le_pow_right hd (show 1 ≤ 3 by decide)
  constructor
  · intro S hs
    rcases mem_union.mp hs with hu | hu
    · exact (ha.size S hu).2
    · obtain ⟨v, _, rfl⟩ := mem_image.mp hu
      exact (hreg v).le.trans he
  · intro v
    have hs : ((given G A).filter fun S => v ∈ S) ⊆ (A.filter fun S => v ∈ S) ∪
        (G.neighborFinset v).image (fun x => G.neighborFinset x) := by
      intro S h
      obtain ⟨hS, hv⟩ := mem_filter.mp h
      rcases mem_union.mp hS with hu | hu
      · exact mem_union_left _ (mem_filter.mpr ⟨hu, hv⟩)
      · obtain ⟨x, _, rfl⟩ := mem_image.mp hu
        exact mem_union_right _ (mem_image.mpr
          ⟨x, (G.mem_neighborFinset _ _).mpr ((G.mem_neighborFinset _ _).mp hv).symm, rfl⟩)
    rw [two_mul]
    exact (card_le_card hs).trans ((card_union_le _ _).trans
      (Nat.add_le_add (ha.overlap v) (card_image_le.trans ((hreg v).le.trans he))))

lemma given_neighbor (G : SimpleGraph V) (A : Finset (Finset V)) (x : V) :
    G.neighborFinset x ∈ given G A :=
  mem_union_right _ (mem_image.mpr ⟨x, mem_univ _, rfl⟩)

omit [Fintype V] in
lemma sample_bits [DecidableEq J] (hd : Large d) (hp : 0 ≤ p) (hp' : p ≤ 1) (ha : Tested A d)
    (k : V → J) (E : Bool → Finset V)
    (hk : ∀ j, ((E false ∪ E true).filter fun x => k x = j).card ≤ 2) :
    ∃ z : J → Bool, ∀ S ∈ A, ∀ b : Bool, good p d b ((S ∩ E b).card : ℝ)
      (((S ∩ E b).filter fun x => z (k x) = true).card : ℝ) := by
  let T (i : ↥A × Bool) := i.1.val ∩ E i.2
  let w (i : ↥A × Bool) (j : J) : ℕ := ((T i).filter fun x => k x = j).card
  let B (j : J) := (E false ∪ E true).filter fun x => k x = j
  have sub (i : ↥A × Bool) (j : J) : ((T i).filter fun x => k x = j) ⊆ B j := by
    intro x hx
    obtain ⟨hu, he⟩ := mem_filter.mp hx
    have hh := (mem_inter.mp hu).2
    refine mem_filter.mpr ⟨?_, he⟩
    cases h : i.2 <;> rw [h] at hh
    · exact mem_union_left _ hh
    · exact mem_union_right _ hh
  have hw (i) (j) : 0 ≤ (w i j : ℝ) ∧ (w i j : ℝ) ≤ 4 := by
    have h1 : w i j ≤ 2 := (card_le_card (sub _ _)).trans (hk _)
    exact ⟨Nat.cast_nonneg _, by exact_mod_cast (show w i j ≤ 4 by omega)⟩
  have he (i) : ∑ j, w i j = (T i).card := by
    simpa [w] using sum_card_fiberwise_eq_card_filter (T i) univ k
  have hr (i) : (univ.filter fun j => (w i j : ℝ) ≠ 0).card ≤ d ^ 3 :=
    (Cycles.support_count (w i)).trans ((he i).le.trans
      ((card_le_card inter_subset_left).trans (ha.size _ i.1.property)))
  have hc (j) : (univ.filter fun i => (w i j : ℝ) ≠ 0).card ≤ 8 * d ^ 3 := by
    let H (x : V) := univ.filter fun i : ↥A × Bool => x ∈ i.1.val
    have hH (x) : (H x).card ≤ 4 * d ^ 3 := by
      have hh : (H x).card ≤ ((A.filter fun U => x ∈ U) ×ˢ (univ : Finset Bool)).card := by
        refine card_le_card_of_injOn (fun i => (i.1.val, i.2)) ?_ ?_
        · exact fun i hi => mem_product.mpr ⟨mem_filter.mpr ⟨i.1.property, (mem_filter.mp hi).2⟩,
            mem_univ _⟩
        · exact fun _ _ _ _ e => Prod.ext (Subtype.ext (Prod.mk.inj e).1) (Prod.mk.inj e).2
      rw [card_product, card_univ, Fintype.card_bool] at hh
      have := ha.overlap x
      omega
    have hsub : (univ.filter fun i => (w i j : ℝ) ≠ 0) ⊆ (B j).biUnion H := by
      intro i hi
      have hw' : 0 < w i j := Nat.pos_of_ne_zero
        (fun e => (mem_filter.mp hi).2 (by rw [e, Nat.cast_zero]))
      obtain ⟨x, hx⟩ := card_pos.mp hw'
      exact mem_biUnion.mpr ⟨x, sub i j hx, mem_filter.mpr ⟨mem_univ _,
        (mem_inter.mp (mem_filter.mp hx).1).1⟩⟩
    refine (card_le_card hsub).trans (card_biUnion_le.trans
      ((sum_le_sum (s := B j) (fun x _ => hH x)).trans ?_))
    rw [sum_const, smul_eq_mul]
    exact (Nat.mul_le_mul_right _ (hk j)).trans (by ring_nf; omega)
  obtain ⟨z, hz⟩ := sample hd hp hp' (fun i j => w i j) Prod.snd hw hr hc
  have he' (i) : Sampling.draws (fun j => w i j) z =
      (((T i).filter fun x => z (k x) = true).card : ℝ) := by
    have e := sum_card_fiberwise_eq_card_filter (T i) (univ.filter fun j => z j = true) k
    simp only [mem_filter, mem_univ, true_and] at e
    unfold Sampling.draws
    rw [← sum_filter, ← Nat.cast_sum]
    exact congrArg (fun n : ℕ => (n : ℝ)) e
  refine ⟨z, fun S hS b => ?_⟩
  have h := hz (⟨S, hS⟩, b)
  rw [← Nat.cast_sum, he, he'] at h
  exact h

end LinearArboricity.Cover
