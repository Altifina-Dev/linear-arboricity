import LinearArboricity.WalkGoal
import LinearArboricity.Hits

/-! Degree, blocked-neighbor and outgoing-edge tests. Deleting any
subset of the positions preserves the read and overlap bounds. -/

open Finset Real SimpleGraph
open scoped Classical

namespace LinearArboricity.Splitting
open Diffusion Potential

universe u

variable {V J I : Type u} [Fintype V] [Fintype J] [Fintype I] {F : SimpleGraph V}
    {h n : V → ℝ} {S : V → Finset J} {R : I → Finset J} {D K : ℕ} {a c x : ℝ}

structure Counts (D : ℕ) (R : I → Finset J) (c : ℝ) : Prop where
  size : ∀ i, (R i).card ≤ D
  overlap : ∀ j, ((univ.filter fun i => j ∈ R i).card : ℝ) ≤ c

omit [Fintype J] in
theorem Counts.restrict (h : Counts D R c) {R' : I → Finset J} (hs : ∀ i, R' i ⊆ R i) :
    Counts D R' c := by
  refine ⟨fun i => (card_le_card (hs i)).trans (h.size i),fun j => ?_⟩
  apply le_trans _ (h.overlap j)
  exact Nat.cast_le.mpr (card_le_card fun i hi =>
    mem_filter.mpr ⟨mem_univ _,hs i (mem_filter.mp hi).2⟩)

def Deviations (p : ℝ) (R : I → Finset J) (v : I → ℝ) (z : J → Bool) : Prop :=
  ∀ i b, |hits (R i) z b - share p b * (R i).card| ≤ v i

theorem row_degree (g : Transfer.Large K D) : (D : ℝ) ≤ rowLimit (log D) := by
  have he := g.log
  unfold rowLimit
  rw [← log_le_iff_le_exp g.cover.pos]
  nlinarith

omit [Fintype J] in
theorem Counts.goal (h : Counts D R c) (g : Transfer.Large K D) (p : ℝ)
    {v : I → ℝ} (ht : ∀ i, Test (log D ^ 60) (R i) (fun _ => 1) (v i)) :
    Goal (log D) p (Deviations p R v) c := by
  refine ⟨I,inferInstance,R,fun _ _ => 1,v,ht,
    fun i => (Nat.cast_le.mpr (h.size i)).trans (row_degree g),h.overlap,?_⟩
  intro z hz i b
  rw [hit_dev]
  exact hz i

omit [Fintype J] in
theorem Counts.outward (h : Counts D R c) (g : Transfer.Large K D) (p : ℝ) :
    Goal (log D) p (Deviations p R (fun i => orientMargin (log D) (R i).card)) c :=
  h.goal g p fun _ => orientation (by linarith only [g.log]) _

omit [Fintype J] in
theorem Counts.degree (h : Counts D S c) (g : Transfer.Large K D) (p : ℝ)
    (hn : ∀ y, log D ^ 1100 ≤ n y) (hs : ∀ y, ((S y).card : ℝ) ≤ n y) :
    Goal (log D) p (Deviations p S (fun y => copyMargin (log D) (n y))) c :=
  h.goal g p fun y => copy (by linarith only [g.log]) (hn y) _ (hs y)

end LinearArboricity.Splitting
