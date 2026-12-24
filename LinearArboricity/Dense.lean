import LinearArboricity.DenseGlue

/-!
Derivation of v44 Theorem 2.2 from Lemma 5.1, lines 1327–1359.
The fixed threshold of the layout lemma is explicit. Internal graphs live on
the ambient vertex type and are edgeless outside U.
-/

open scoped Classical
open Finset

namespace LinearArboricity.Dense

universe u

/-- Lemma 5.1 at fixed constants. T i is the vertex set of the pairs of
color i. The map p i records their partners. Each prescribed pair is joined
in its linear forest, where it has degree one at each end. -/
def LayoutLemma (V : Type u) [Fintype V] (N : ℕ) (η₀ : ℝ) : Prop :=
  ∀ (G : SimpleGraph V) (U : Finset V) (q : ℕ), N ≤ U.card → 0 < q →
    (∀ x ∈ U, (1 - η₀) * U.card ≤ (degIn G U x : ℝ)) →
    ∀ (T I : Fin q → Finset V) (p : Fin q → V → V),
    (∀ i, T i ⊆ U ∧ I i ⊆ U ∧ Disjoint (T i) (I i) ∧ (T i).Nonempty ∧ PairsOn (T i) (p i) ∧
      ((T i ∪ I i).card : ℝ) ≤ η₀ * U.card) →
    (∀ x ∈ U, degIn G U x + ∑ i, weight (T i) (I i) x = 2 * q) →
    ∃ K : Fin q → SimpleGraph V, Partitions (interior G U) K ∧
      ∀ i, (∀ x ∈ U, (K i).degree x + weight (T i) (I i) x = 2) ∧
        ∀ x ∈ T i, (K i).Reachable x (p i x)

variable {V : Type u} [Fintype V] {d q N : ℕ} {η η₀ : ℝ}

/-- The single-cluster extension at degree d. One can take η = η₀/20 when
η₀ < 2. The smaller choices work as well. -/
theorem single_cluster_of_layout (hl : LayoutLemma V N η₀)
    (hq : 2 * q = d + 1) (hn : N ≤ q)
    (hη : 0 < η) (hsmall : η < 1 / 10) (hscale : 20 * η ≤ η₀)
    (hd : 4 ≤ η * d) : SingleClusterExtension V d q η := by
  intro G U F hG hF hc
  have hnU := size_ge hc hq
  have hscale' : 10 * η * d ≤ η₀ * U.card := by
    have hu : (d : ℝ) ≤ 2 * U.card := by exact_mod_cast (show d ≤ 2 * U.card by omega)
    linarith [mul_le_mul_of_nonneg_left hu hη.le,
      mul_le_mul_of_nonneg_right hscale (Nat.cast_nonneg U.card)]
  have hmin : ∀ x ∈ U, (1 - η₀) * U.card ≤ (degIn G U x : ℝ) := by
    intro x hx
    linarith [hG.1, (hG.2 x hx).2]
  obtain ⟨E, he⟩ := assign_ends hG hF hc hq hsmall
  let T := fun i => terminals (F i) U (E i)
  let I := fun i => isolated (F i) U
  choose p hp hsafe using he.pairs hF
  have hsets : ∀ i, T i ⊆ U ∧ I i ⊆ U ∧ Disjoint (T i) (I i) ∧ (T i).Nonempty ∧
      PairsOn (T i) (p i) ∧ ((T i ∪ I i).card : ℝ) ≤ η₀ * U.card := by
    intro i
    refine ⟨filter_subset _ _, filter_subset _ _, ?_, ?_, hp i, ?_⟩
    · apply Finset.disjoint_left.mpr
      intro x hx hy
      have hd2 : (F i).degree x = 2 := (mem_filter.mp hy).2
      rcases (mem_filter.mp hx).2 with hx1 | hxe
      · omega
      · have := he.free i x hxe
        omega
    · obtain ⟨x, hx⟩ := he.nonempty i
      exact ⟨x, mem_filter.mpr ⟨he.subset i hx, .inr hx⟩⟩
    · have hsize : (T i ∪ I i).card ≤ cutSize (F i) U + 4 := by
        have hsum : (T i).card + 2 * (I i).card = cutSize (F i) U + (E i).card :=
          sum_weight (hF.1 i) (hF.2.1 i) (he.subset i) (he.free i)
        have := he.small i
        have := card_union_le (T i) (I i)
        omega
      have hsize' : ((T i ∪ I i).card : ℝ) ≤ (cutSize (F i) U : ℝ) + 4 := by
        exact_mod_cast hsize
      linarith [hc.1 i]
  obtain ⟨K, hK, hpaths⟩ := hl G U q (hn.trans hnU) (by omega) hmin T I p hsets
    (fun _ hx => he.weight_identity hG hF hq hx)
  refine ⟨fun i => F i ⊔ K i, glue_partitions hF hK ?_, fun _ => le_sup_left⟩
  intro i
  exact glue_linear rfl (hF.1 i) (hK.1 i) (hF.2.1 i) (hK.2.1 i) (he.free i)
    (hsafe i) (hp i) (hpaths i).1 (hpaths i).2

end LinearArboricity.Dense
