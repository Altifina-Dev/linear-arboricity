import LinearArboricity.Compression
import Mathlib.Tactic.Linarith

/-!
# Iterating neighborhood compression

The iteration in Lemma 2.5 only needs the reversal statement of Lemma 2.4.
Maximize the sum of squared degrees among graphs with the required invariants.
A pair of incomparable small neighborhoods would permit a strict increase.
-/

open scoped Classical
open Finset

namespace LinearArboricity

universe u

variable {V : Type u} [Fintype V] {G H : SimpleGraph V} {u v : V} {I : Finset V}
  {a q : ℕ}

/-- The exact one-step statement of Lemma 2.4. -/
def Reversal (V : Type u) [Fintype V] : Prop :=
  ∀ (G : SimpleGraph V) (u v : V), u ≠ v → ¬ G.Adj u v →
    ∀ {q : ℕ} (F : Fin q → SimpleGraph V), Partitions (compress G u v) F →
      ∃ F', Partitions G F' ∧ ∀ i, AgreesOutside {u, v} (F' i) (F i)

/-- The input maintained at every step of Lemma 2.5. -/
structure IndependentBound (G : SimpleGraph V) (I : Finset V) (a : ℕ) : Prop where
  indep : ∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y
  bound : ∀ x ∈ I, G.degree x ≤ a

/-- Conditions (1) and (3), together with preservation of the number of
edges incident to I. -/
structure CompressionResult (G H : SimpleGraph V) (I : Finset V) (a : ℕ) : Prop
    extends IndependentBound H I a where
  agree : AgreesOutside I H G
  total : ∑ x ∈ I, H.degree x = ∑ x ∈ I, G.degree x
  reverse : ∀ {q : ℕ} (F : Fin q → SimpleGraph V), Partitions H F →
    ∃ F', Partitions G F' ∧ ∀ i, AgreesOutside I (F' i) (F i)

def SmallChain (H : SimpleGraph V) (I : Finset V) (a : ℕ) : Prop :=
  ∀ u ∈ I, 2 * H.degree u ≤ a → ∀ v ∈ I, 2 * H.degree v ≤ a →
    H.neighborFinset u ⊆ H.neighborFinset v ∨ H.neighborFinset v ⊆ H.neighborFinset u

omit [Fintype V] in
theorem pair_subset (hu : u ∈ I) (hv : v ∈ I) : ({u, v} : Finset V) ⊆ I := by
  intro x hx
  rcases mem_insert.mp hx with rfl | hx
  · exact hu
  · exact mem_singleton.mp hx ▸ hv

theorem IndependentBound.compress (h : IndependentBound H I a) (hu : u ∈ I)
    (hv : v ∈ I) (hdu : 2 * H.degree u ≤ a) (hdv : 2 * H.degree v ≤ a) :
    IndependentBound (compress H u v) I a := by
  have hn := h.indep u hu v hv
  constructor
  · intro x hx y hy
    have ns (z) (hz : z ∈ I) : ¬ (H.Adj v z ∧ ¬ H.Adj u z) :=
      fun h' ↦ h.indep v hv z hz h'.1
    simpa [LinearArboricity.compress, switched, ns x hx, ns y hy] using h.indep x hx y hy
  · intro x hx
    by_cases hxu : x = u
    · rw [hxu, ← SimpleGraph.card_neighborFinset_eq_degree, compress_neighbors_left hn]
      apply (card_union_le _ _).trans
      rw [SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.card_neighborFinset_eq_degree]
      omega
    by_cases hxv : x = v
    · rw [hxv, ← SimpleGraph.card_neighborFinset_eq_degree, compress_neighbors_right]
      exact (card_le_card inter_subset_left).trans (h.bound u hu)
    exact (switched_degree_outside hxu hxv).trans_le (h.bound x hx)

/-- In comparing two sums, all terms other than u and v cancel. -/
theorem compress_compare (hu : u ∈ I) (hv : v ∈ I) (hne : u ≠ v) (f : ℕ → ℕ) :
    ∑ x ∈ I, f ((compress H u v).degree x) =
      (∑ x ∈ I \ {u, v}, f (H.degree x)) +
        (f ((compress H u v).degree u) + f ((compress H u v).degree v)) ∧
    ∑ x ∈ I, f (H.degree x) =
      (∑ x ∈ I \ {u, v}, f (H.degree x)) + (f (H.degree u) + f (H.degree v)) := by
  have hsub := pair_subset hu hv
  have hrest : ∑ x ∈ I \ {u, v}, f ((compress H u v).degree x) =
      ∑ x ∈ I \ {u, v}, f (H.degree x) := by
    refine sum_congr rfl fun x hx ↦ congrArg f ?_
    exact (switched_agrees _ _ _ _).degree x (mem_sdiff.mp hx).2
  constructor
  · rw [← sum_sdiff hsub, hrest]
    simp [hne]
  · rw [← sum_sdiff hsub]
    simp [hne]

theorem CompressionResult.step (hr : Reversal V) (h : CompressionResult G H I a)
    (hu : u ∈ I) (hv : v ∈ I) (hne : u ≠ v)
    (hdu : 2 * H.degree u ≤ a) (hdv : 2 * H.degree v ≤ a) :
    CompressionResult G (compress H u v) I a := by
  have hn := h.indep u hu v hv
  refine ⟨h.toIndependentBound.compress hu hv hdu hdv,
    ((switched_agrees _ _ _ _).mono (pair_subset hu hv)).trans h.agree, ?_, ?_⟩
  · obtain ⟨hnew, hold⟩ := compress_compare (H := H) hu hv hne id
    simp only [id_eq] at hnew hold
    rw [← h.total, hnew, hold, ← SimpleGraph.card_neighborFinset_eq_degree,
      ← SimpleGraph.card_neighborFinset_eq_degree (compress H u v) v,
      compress_neighbors_left hn, compress_neighbors_right, card_union_add_card_inter]
    simp
  · intro q F hF
    obtain ⟨F', hF', ha⟩ := hr H u v hne hn F hF
    obtain ⟨F'', hF'', hb⟩ := h.reverse F' hF'
    exact ⟨F'', hF'', fun i ↦ (hb i).trans ((ha i).mono (pair_subset hu hv))⟩

omit [Fintype V] in
theorem union_inter_square_lt {A B : Finset V} (hab : ¬ A ⊆ B) (hba : ¬ B ⊆ A) :
    A.card ^ 2 + B.card ^ 2 < (A ∪ B).card ^ 2 + (A ∩ B).card ^ 2 := by
  have ha : (A ∩ B).card < A.card :=
    card_lt_card ⟨inter_subset_left, fun h ↦ hab (h.trans inter_subset_right)⟩
  have hb : (A ∩ B).card < B.card :=
    card_lt_card ⟨inter_subset_right, fun h ↦ hba (h.trans inter_subset_left)⟩
  obtain ⟨x, hx⟩ := Nat.exists_eq_add_of_le ha.le
  obtain ⟨y, hy⟩ := Nat.exists_eq_add_of_le hb.le
  have hadd := card_union_add_card_inter A B
  have hu : (A ∪ B).card = (A ∩ B).card + x + y := by omega
  have hpos : 0 < x * y := Nat.mul_pos (by omega) (by omega)
  rw [hx, hy, hu]
  nlinarith only [hpos]

theorem compress_to_chain (hr : Reversal V) (h : IndependentBound G I a) :
    ∃ H, CompressionResult G H I a ∧ SmallChain H I a := by
  let S := univ.filter (fun H ↦ CompressionResult G H I a)
  have hg : G ∈ S := mem_filter.mpr ⟨mem_univ _, h, .refl _ _, rfl,
    fun F hF ↦ ⟨F, hF, fun _ ↦ .refl _ _⟩⟩
  obtain ⟨H, hH, hmax⟩ := S.exists_max_image (fun H ↦ ∑ x ∈ I, H.degree x ^ 2) ⟨G, hg⟩
  have hc := (mem_filter.mp hH).2
  refine ⟨H, hc, fun u hu hdu v hv hdv ↦ ?_⟩
  by_contra! hbad
  have hne : u ≠ v := by
    rintro rfl
    exact hbad.1 (Subset.refl _)
  have hstep := hc.step hr hu hv hne hdu hdv
  have hle := hmax (compress H u v) (mem_filter.mpr ⟨mem_univ _, hstep⟩)
  obtain ⟨hnew, hold⟩ := compress_compare (H := H) hu hv hne (fun n ↦ n ^ 2)
  rw [hnew, hold, add_le_add_iff_left] at hle
  simp only [← SimpleGraph.card_neighborFinset_eq_degree,
    compress_neighbors_left (hc.indep u hu v hv), compress_neighbors_right] at hle
  exact (union_inter_square_lt hbad.1 hbad.2).not_ge hle

end LinearArboricity
