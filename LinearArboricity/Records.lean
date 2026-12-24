import LinearArboricity.Ears

/-! The choices for the last ear are its length, its two old endpoints,
and a walk record between the two endpoints. -/

open Finset SimpleGraph
open scoped Classical

namespace LinearArboricity.Potential

universe u

variable {V : Type u} [Fintype V] {G : SimpleGraph V} {U : Finset V}
    {x : V} {D : ℝ} {w : V → V → ℝ} {m s k g : ℕ}

theorem union_bound {A B : Type*} [DecidableEq B] {S : Finset A} {T : A → Finset B}
    {b : ℝ} (h : ∀ a ∈ S, ((T a).card : ℝ) ≤ b) :
    ((S.biUnion T).card : ℝ) ≤ S.card * b := by
  calc
    _ ≤ ∑ a ∈ S, ((T a).card : ℝ) := by
      exact_mod_cast (card_biUnion_le : (S.biUnion T).card ≤ ∑ a ∈ S, (T a).card)
    _ ≤ ∑ _a ∈ S, b := sum_le_sum h
    _ = _ := by simp

noncomputable def records (G : SimpleGraph V) (U : Finset V) (x : V) (s m : ℕ) :=
  univ.filter fun r : Record V => Grown G x r.1 r.2 s ∧ r.2.card = m ∧ r.1 ⊆ U

noncomputable def nextEar (G : SimpleGraph V) (U : Finset V) (w : V → V → ℝ)
    (k : ℕ) (r : Record V) :=
  (r.1 ×ˢ r.1).biUnion fun ab =>
    (ears G U w ab.1 ab.2 k).image fun t => (r.1 ∪ t.1,r.2 ∪ t.2)

theorem Weights.next_le (a : Weights G U w D) {r : Record V}
    (hr : r ∈ records G U x s (m-k)) :
    ((nextEar G U w k r).card : ℝ) ≤ ((m : ℝ)+1)^2 * (2 * D)^k := by
  obtain ⟨_,h,he,hu⟩ := mem_filter.mp hr
  have hc : (r.1.card : ℝ) ≤ m+1 := by
    have := h.props.2.2
    exact_mod_cast (show r.1.card ≤ m+1 by omega)
  have := a.positive
  apply le_trans (b := ((r.1 ×ˢ r.1).card : ℝ) * (2 * D)^k)
  · apply union_bound
    intro ab hab
    obtain ⟨h₁,h₂⟩ := mem_product.mp hab
    exact le_trans (Nat.cast_le.mpr card_image_le) (a.ears_le (hu h₁) (hu h₂) k)
  · rw [card_product,Nat.cast_mul,sq]
    gcongr

theorem Weights.last (a : Weights G U w D) :
    records G U x (s+1) m ⊆ (range (m+1)).biUnion fun k =>
      (records G U x s (m-k)).biUnion (nextEar G U w k) := by
  rintro ⟨A,B⟩ hr
  obtain ⟨_,h,he,hu⟩ := mem_filter.mp hr
  change Grown G x A B (s+1) at h
  change B.card = m at he
  change A ⊆ U at hu
  cases h with
  | @step A B _ y z h p hp =>
    rw [hp.card] at he
    have hz : ∀ t ∈ p.support, t ∈ U :=
      fun t ht => hu (mem_union_right _ (List.mem_toFinset.mpr ht))
    exact mem_biUnion.mpr ⟨p.length,mem_range.mpr (by omega),mem_biUnion.mpr
      ⟨(A,B),mem_filter.mpr ⟨mem_univ _,h,show B.card = m - p.length by omega,
        Subset.trans subset_union_left hu⟩,mem_biUnion.mpr
      ⟨(y,z),mem_product.mpr ⟨hp.start,hp.stop⟩,mem_image.mpr
      ⟨_,a.mem_ears p hz hp.positive,rfl⟩⟩⟩⟩

end LinearArboricity.Potential
