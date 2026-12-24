import LinearArboricity.DenseRestore

/-!
Reduction of v44 Lemma 5.1 to its one-pair case, lines 1385–1402.
At each step the prescribed pair x,y is removed, an unused path x–z–y
is reserved and x,y,z become isolated in that color. Restoring paths in
reverse order gives the requested decomposition of the initial graph.
-/

open scoped Classical
open Finset

namespace LinearArboricity.Dense

universe u

variable {V : Type u} [Fintype V] {H : SimpleGraph V} {q : ℕ} {U : Finset V}
  {T I : Fin q → Finset V} {p : Fin q → V → V} {γ ε : ℝ} {N : ℕ}

lemma Valid.two_le (hv : Valid H U T I p) (i : Fin q) : 2 ≤ (T i).card := by
  obtain ⟨x, hx⟩ := hv.nonempty i
  obtain ⟨hy, hne, _⟩ := hv.pairs i x hx
  have hs : {p i x, x} ⊆ T i := insert_subset hy (singleton_subset_iff.mpr hx)
  exact (card_pair hne).symm.trans_le (card_le_card hs)

theorem reserve_paths {H : SimpleGraph V} {T I : Fin q → Finset V}
    (hc : Scale U q γ) (hv : Valid H U T I p) (hs : SparseSupports U T I γ)
    (done : ∀ (J : SimpleGraph V) (T' I' : Fin q → Finset V), Valid J U T' I' p →
      SparseSupports U T' I' γ → (∀ i, (T' i).card = 2) → Solved J T' I' U p) :
    Solved H T I U p := by
  by_cases h : ∀ i, (T i).card = 2
  · exact done H T I hv hs h
  push_neg at h
  obtain ⟨c, hc'⟩ := h
  obtain ⟨x, hx⟩ := hv.nonempty c
  obtain ⟨z, hxz, hyz, hfresh, hl⟩ := hv.middle hc hs c hx (hv.pairs c x hx).1
  have s : Short H U T I p c x (p c x) z :=
    ⟨hv, lt_of_le_of_ne (hv.two_le c) (Ne.symm hc'), hx, rfl, hxz, hyz, hfresh⟩
  exact s.restore (reserve_paths hc s.restricted (s.sparse hs hl) done)
termination_by ∑ i, (T i).card
decreasing_by exact s.fewer_total

/-- Lemma 5.1 with a single pair per color. H has no edges outside U. -/
def OnePairLemma (V : Type u) [Fintype V] (N : ℕ) (ε : ℝ) : Prop :=
  ∀ (H : SimpleGraph V) (U : Finset V) (q : ℕ) (T I : Fin q → Finset V) (p : Fin q → V → V),
    N ≤ U.card → 0 < q → Valid H U T I p → (∀ i, (T i).card = 2) →
    (∀ x ∈ U, (1 - ε) * U.card ≤ (H.degree x : ℝ)) →
    (∀ i, ((T i ∪ I i).card : ℝ) ≤ ε * U.card) → Solved H T I U p

theorem layout_of_one_pair (hone : OnePairLemma V N ε) (hg : 0 < γ)
    (hsmall : γ ≤ 1 / 100) (hscale : 11 * γ ≤ ε) {M : ℕ} (hm : 1 / γ ≤ M) :
    LayoutLemma V (max N M) (γ ^ 2) := by
  intro G U q hn hq hmin T I p hsets hw
  obtain ⟨hn', hm'⟩ := max_le_iff.mp hn
  have hl : 1 ≤ γ * U.card := by
    rw [mul_comm, ← div_le_iff₀ hg]
    exact hm.trans (by exact_mod_cast hm')
  have hu : 0 < U.card := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h, Nat.cast_zero, mul_zero] at hl
    exact one_pos.not_ge hl
  have hv : Valid (interior G U) U T I p := by
    refine ⟨fun _ _ h => h.2.1, fun i => (hsets i).1, fun i => (hsets i).2.1,
      fun i => (hsets i).2.2.1, fun i => (hsets i).2.2.2.1, fun i => (hsets i).2.2.2.2.1,
      fun x hx => ?_⟩
    rw [interior_degree G hx]
    exact hw x hx
  have hmin' : ∀ x ∈ U, (1 - γ ^ 2) * U.card ≤ ((interior G U).degree x : ℝ) := by
    intro x hx
    rw [interior_degree G hx]
    exact hmin x hx
  obtain ⟨hc, hs⟩ := hv.initialize hu hg hsmall hl (fun i => (hsets i).2.2.2.2.2) hmin'
  refine reserve_paths hc hv hs ?_
  intro J T' I' hv' hs' ht'
  refine hone J U q T' I' p hn' hq hv' ht' ?_ ?_
  · intro x hx
    exact le_trans (mul_le_mul_of_nonneg_right (sub_le_sub_left hscale 1) (Nat.cast_nonneg _))
      (hv'.minimum hc hs' hx)
  · intro i
    have hg' : 2 * γ ^ 2 ≤ ε := by nlinarith only [hg, hsmall, hscale]
    exact (hs'.size i).trans (mul_le_mul_of_nonneg_right hg' (Nat.cast_nonneg _))

def OnePairLayouts : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∃ N : ℕ, ∀ (V : Type u) [Fintype V] [Nonempty V],
    OnePairLemma V N ε

theorem layouts_of_one_pair (h : OnePairLayouts.{u}) : Layouts.{u} := by
  obtain ⟨ε, he, N, hone⟩ := h
  let γ := min (ε / 11) (1 / 100)
  have hg : 0 < γ := lt_min (by positivity) (by positivity)
  have hs : 11 * γ ≤ ε := by linarith only [show γ ≤ ε / 11 from min_le_left _ _]
  obtain ⟨M, hm⟩ := exists_nat_gt (1 / γ)
  exact ⟨γ ^ 2, by positivity, max N M,
    fun V _ _ => layout_of_one_pair (hone V) hg (min_le_right _ _) hs hm.le⟩

theorem extension_of_one_pair (h : OnePairLayouts.{u}) : DenseExtension.{u} :=
  extension_of_layouts (layouts_of_one_pair h)

end LinearArboricity.Dense
