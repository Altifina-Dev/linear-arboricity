import LinearArboricity.DenseHamilton
import Mathlib.Algebra.BigOperators.Fin

/-! Removing and restoring the last color, v44 §5.1. -/

open scoped Classical
open Finset

namespace LinearArboricity.Dense

universe u

variable {V : Type u} [Fintype V] {H P : SimpleGraph V} {q : ℕ} {U : Finset V}
  {T I : Fin (q + 1) → Finset V} {p : Fin (q + 1) → V → V}

def removeColor (H P : SimpleGraph V) : SimpleGraph V := H \ P

def initial {α : Type*} (f : Fin (q + 1) → α) : Fin q → α :=
  fun i => f i.castSucc

lemma degree_removeColor (hle : P ≤ H) (x : V) :
    (removeColor H P).degree x + P.degree x = H.degree x := by
  have he : (removeColor H P).neighborFinset x = H.neighborFinset x \ P.neighborFinset x := by
    ext y
    simp [removeColor]
  have hs : P.neighborFinset x ⊆ H.neighborFinset x := by
    intro y hy
    exact (H.mem_neighborFinset x y).mpr (hle ((P.mem_neighborFinset x y).mp hy))
  rw [← SimpleGraph.card_neighborFinset_eq_degree, he, ← SimpleGraph.card_neighborFinset_eq_degree,
    card_sdiff_add_card_eq_card hs]
  rfl

lemma Valid.remove (hv : Valid H U T I p) (hle : P ≤ H)
    (hd : ∀ x ∈ U, P.degree x + weight (T (Fin.last q)) (I (Fin.last q)) x = 2) :
    Valid (removeColor H P) U (initial T) (initial I) (initial p) := by
  refine ⟨fun _ _ h => hv.confined h.1, fun i => hv.terms i.castSucc,
    fun i => hv.isolates i.castSucc, fun i => hv.disjoint i.castSucc,
    fun i => hv.nonempty i.castSucc, fun i => hv.pairs i.castSucc, ?_⟩
  intro x hx
  have hw := hv.wheel x hx
  rw [Fin.sum_univ_castSucc, ← degree_removeColor hle x] at hw
  have := hd x hx
  unfold initial
  omega

lemma append_partition {K : Fin q → SimpleGraph V} (hp : Partitions (removeColor H P) K)
    (hP : IsLinearForest P) (hle : P ≤ H) :
    Partitions H (fun i => Fin.lastCases P K i : Fin (q + 1) → SimpleGraph V) := by
  let J := (fun i => Fin.lastCases P K i : Fin (q + 1) → SimpleGraph V)
  have he : J (Fin.last q) = P := by simp [J]
  have hc (i : Fin q) : J i.castSucc = K i := by simp [J]
  have hsub : ∀ i, J i ≤ H := by
    intro i
    induction i using Fin.lastCases with
    | last => rwa [he]
    | cast i =>
      rw [hc]
      exact fun _ _ h => (hp.2.1 i h).1
  change Partitions H J
  refine ⟨?_, hsub, fun x y => ⟨?_, fun h => ?_⟩⟩
  · intro i
    induction i using Fin.lastCases with
    | last => rwa [he]
    | cast i => rw [hc]; exact hp.1 i
  · intro h
    by_cases hxy : P.Adj x y
    · refine ⟨Fin.last q, by simpa only [he], ?_⟩
      intro i
      induction i using Fin.lastCases with
      | last => exact fun _ => rfl
      | cast i =>
        simp only [hc]
        exact fun hi => False.elim ((hp.2.1 i hi).2 hxy)
    · obtain ⟨i, hi, hu⟩ := (hp.2.2 x y).mp ⟨h, hxy⟩
      refine ⟨i.castSucc, by simpa only [hc], ?_⟩
      intro j
      induction j using Fin.lastCases with
      | last =>
        simp only [he]
        exact fun hj => False.elim (hxy hj)
      | cast j =>
        simp only [hc]
        exact fun hj => congrArg Fin.castSucc (hu j hj)
  · obtain ⟨i, hi, _⟩ := h
    exact hsub i hi

lemma restore_color (hP : IsLinearForest P) (hle : P ≤ H)
    (hd : ∀ x ∈ U, P.degree x + weight (T (Fin.last q)) (I (Fin.last q)) x = 2)
    (hr : ∀ x ∈ T (Fin.last q), P.Reachable x (p (Fin.last q) x))
    (h : Solved (removeColor H P) (initial T) (initial I) U (initial p)) :
    Solved H T I U p := by
  obtain ⟨K, hK, hs⟩ := h
  refine ⟨_, append_partition hK hP hle, ?_⟩
  intro i
  induction i using Fin.lastCases with
  | last =>
    rw [Fin.lastCases_last]
    exact ⟨hd, hr⟩
  | cast i =>
    rw [Fin.lastCases_castSucc]
    exact hs i

end LinearArboricity.Dense
