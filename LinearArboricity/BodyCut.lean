import LinearArboricity.CompressionBound
import LinearArboricity.Growth

/-! Initial bipartite graph for the extraction in §8.2. A greedy partition
already captures at least half the edges. -/

open Finset SimpleGraph
open scoped Classical

namespace LinearArboricity.Body

universe u

variable {V : Type u} [Fintype V] {H J : SimpleGraph V} {U X Y : Finset V} {v : V}

noncomputable def between (H : SimpleGraph V) (X Y : Finset V) :=
  ∑ x ∈ X, degIn H Y x

noncomputable def inc (H : SimpleGraph V) (U : Finset V) := between H U U

lemma between_comm (H : SimpleGraph V) (X Y : Finset V) :
    between H X Y = between H Y X := degIn_exchange H X Y

lemma deg_union (H : SimpleGraph V) (h : Disjoint X Y) (v : V) :
    degIn H (X ∪ Y) v = degIn H X v + degIn H Y v := by
  unfold degIn
  rw [inter_union_distrib_left, card_union_of_disjoint
    (h.mono inter_subset_right inter_subset_right)]

lemma inc_union (H : SimpleGraph V) (h : Disjoint X Y) :
    inc H (X ∪ Y) = inc H X + inc H Y + 2 * between H X Y := by
  unfold inc between
  rw [sum_union h]
  simp_rw [deg_union H h, sum_add_distrib]
  rw [degIn_exchange H Y X]
  omega

@[simp] lemma inc_singleton (H : SimpleGraph V) (v : V) : inc H {v} = 0 := by
  simp [inc, between, degIn_as_sum]

lemma inc_insert (H : SimpleGraph V) (hv : v ∉ U) :
    inc H (insert v U) = inc H U + 2 * degIn H U v := by
  have h := inc_union H (disjoint_singleton_left.mpr hv)
  simpa [between] using h

lemma partition (H : SimpleGraph V) (U : Finset V) :
    ∃ X Y : Finset V, Disjoint X Y ∧ X ∪ Y = U ∧ inc H U ≤ 4 * between H X Y := by
  induction U using Finset.induction_on with
  | empty => exact ⟨∅, ∅, by simp [inc, between]⟩
  | @insert v U hv ih =>
    obtain ⟨X, Y, hd, rfl, hc⟩ := ih
    obtain ⟨hx, hy⟩ := not_or.mp (mt mem_union.mpr hv)
    rw [inc_insert H hv, deg_union H hd]
    rcases le_total (degIn H X v) (degIn H Y v) with h | h
    · refine ⟨insert v X, Y, disjoint_insert_left.mpr ⟨hy, hd⟩, by simp, ?_⟩
      unfold between at hc ⊢
      rw [sum_insert hx]
      omega
    · refine ⟨X, insert v Y, disjoint_insert_right.mpr ⟨hx, hd⟩, by simp, ?_⟩
      rw [between_comm H X] at hc ⊢
      unfold between at hc ⊢
      rw [sum_insert hy]
      omega

def Sides (J : SimpleGraph V) (X : Finset V) : Prop :=
  ∀ u v, J.Adj u v → (u ∈ X ↔ v ∉ X)

def across (H : SimpleGraph V) (X : Finset V) : SimpleGraph V where
  Adj u v := H.Adj u v ∧ (u ∈ X ↔ v ∉ X)
  symm _ _ h := ⟨h.1.symm, by have := h.2; tauto⟩
  loopless _ h := h.1.ne rfl

lemma bipartite (H : SimpleGraph V) (U : Finset V) :
    ∃ D ≤ H, (∃ X, Sides D X) ∧ inc H U ≤ 2 * inc D U := by
  obtain ⟨X, Y, hd, rfl, hc⟩ := partition H U
  let D := across H X
  have he : between D X Y = between H X Y := by
    refine sum_congr rfl fun u hu => ?_
    unfold degIn
    congr 1
    ext v
    simp only [mem_inter, mem_neighborFinset, D, across]
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1,
      iff_of_true hu (disjoint_right.mp hd h.2)⟩, h.2⟩⟩
  refine ⟨D, fun _ _ h => h.1, ⟨X, fun _ _ h => h.2⟩, ?_⟩
  rw [inc_union D hd, he]
  omega

end LinearArboricity.Body
