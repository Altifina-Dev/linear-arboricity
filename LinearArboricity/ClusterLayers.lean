import LinearArboricity.ClusterBlock

/-! Counting candidates by layers in Step 2 of v44 §2.4. The layer index is
zero-based. Layer j consists of the vertices receiving at least j+1 edges. -/

open scoped Classical
open Finset

namespace LinearArboricity.Cluster
universe u

variable {V : Type u} {W D : Finset V} {M : V → Finset V} {d s : ℕ} {θ t : ℝ}

/-- Number of selected edges centered at w. -/
noncomputable def loadAt (D : Finset V) (M : V → Finset V) (w : V) :=
  (D.filter fun v => w ∈ M v).card

noncomputable def layer (W D : Finset V) (M : V → Finset V) (i : ℕ) :=
  W.filter fun w => i < loadAt D M w

lemma load_sum (D W : Finset V) (M : V → Finset V) :
    ∑ w ∈ W, loadAt D M w = ∑ v ∈ D, (M v ∩ W).card := by
  have hw (w : V) : loadAt D M w = ∑ v ∈ D, if w ∈ M v then 1 else 0 := by
    rw [← sum_filter]
    simp [loadAt]
  simp_rw [hw]
  rw [sum_comm]
  apply sum_congr rfl
  intro v _
  rw [← sum_filter, sum_const, smul_eq_mul, mul_one]
  congr 1
  ext w
  simp [and_comm]

lemma layer_sum {n : ℕ} (hm : ∀ w ∈ W, loadAt D M w ≤ n) :
    ∑ i ∈ range n, (layer W D M i).card = ∑ w ∈ W, loadAt D M w := by
  have hi (i : ℕ) : (layer W D M i).card = ∑ w ∈ W, if i < loadAt D M w then 1 else 0 := by
    rw [← sum_filter]
    simp [layer]
  simp_rw [hi]
  rw [sum_comm]
  apply sum_congr rfl
  intro w hw
  have he : (range n).filter (fun i => i < loadAt D M w) = range (loadAt D M w) := by
    ext i
    simp only [mem_filter, mem_range]
    exact ⟨And.right, fun h => ⟨h.trans_le (hm w hw), h⟩⟩
  rw [← sum_filter, he, sum_const, smul_eq_mul, mul_one, card_range]

lemma layer_filter (W D : Finset V) (M : V → Finset V) (good : V → Prop) (i : ℕ) :
    (layer W D M i).filter good = layer (W.filter good) D M i := by
  ext w
  simp [layer, and_assoc, and_comm]

variable [Fintype V] {G : SimpleGraph V}

lemma Selected.load_bound (h : Selected G W D M d s θ t) (w : V) :
    loadAt D M w ≤ degIn G D w := by
  refine card_le_card fun v hv => ?_
  obtain ⟨hd, hm⟩ := mem_filter.mp hv
  obtain ⟨ha, _⟩ := mem_inter.mp (h.edges v hd hm)
  exact mem_inter.mpr ⟨(G.mem_neighborFinset w v).mpr ((G.mem_neighborFinset v w).mp ha).symm, hd⟩

lemma Selected.load_lt (h : Selected G W D M d s θ t) (ht : 0 < t) (w : V) :
    (loadAt D M w : ℝ) < t := by
  by_cases hn : (D.filter fun v => w ∈ M v).Nonempty
  · obtain ⟨v, hv⟩ := hn
    obtain ⟨hd, hm⟩ := mem_filter.mp hv
    exact lt_of_le_of_lt (by exact_mod_cast h.load_bound w) (h.light v hd w hm)
  · simpa [loadAt, not_nonempty_iff_eq_empty.mp hn] using ht

lemma Selected.load_total (h : Selected G W D M d s θ t) :
    ∑ w ∈ W, loadAt D M w = ∑ v ∈ D, (M v).card := by
  rw [load_sum]
  exact sum_congr rfl fun v hv => congrArg card
    (inter_eq_left.mpr (Subset.trans (h.edges v hv) inter_subset_right))

/-- If every sufficiently large layer has enough good centers, count every
selected edge at a good center. At most t layers can contribute any loss. -/
theorem Selected.candidate_bound (h : Selected G W D M d s θ t)
    (ht : 0 < t) (hθ : 0 < θ) {z : ℝ} (hz : 0 ≤ z)
    (good : V → Prop)
    (hgood : ∀ i, z ≤ ((layer W D M i).card : ℝ) →
      θ / 200 * (layer W D M i).card ≤ (((layer W D M i).filter good).card : ℝ)) :
    θ / 200 * (θ * d / 13 * s - z * t) ≤
      ∑ w ∈ W.filter good, (loadAt D M w : ℝ) := by
  let n := ⌊t⌋₊
  have hn : (n : ℝ) ≤ t := Nat.floor_le ht.le
  have hm (w : V) : loadAt D M w ≤ n := Nat.le_floor (h.load_lt ht w).le
  have he (A : Finset V) : (∑ i ∈ range n, ((layer A D M i).card : ℝ)) =
      ∑ w ∈ A, (loadAt D M w : ℝ) := by
    rw [← Nat.cast_sum, ← Nat.cast_sum, layer_sum (fun w _ => hm w)]
  have hi (i : ℕ) : θ / 200 * (((layer W D M i).card : ℝ) - z) ≤
      ((layer (W.filter good) D M i).card : ℝ) := by
    rw [← layer_filter]
    rcases le_total z ((layer W D M i).card : ℝ) with hlarge | hsmall
    · exact le_trans (mul_le_mul_of_nonneg_left (sub_le_self _ hz) (by positivity))
        (hgood i hlarge)
    · exact le_trans (mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr hsmall))
        (Nat.cast_nonneg _)
  have hc := sum_le_sum (s := range n) fun i _ => hi i
  rw [← mul_sum, sum_sub_distrib, he, he, sum_const, nsmul_eq_mul, card_range] at hc
  refine le_trans (mul_le_mul_of_nonneg_left (sub_le_sub ?_ ?_) (by positivity)) hc
  · rw [← Nat.cast_sum, h.load_total, Nat.cast_sum]
    exact h.count
  · rw [mul_comm z t]
    exact mul_le_mul_of_nonneg_right hn hz

theorem Selected.candidate_count (h : Selected G W D M d s θ t)
    (ht : 0 < t) (hθ : 0 < θ) {z : ℝ} (hz : 0 ≤ z) (hsmall : z * t ≤ θ * d * s / 100)
    (good : V → Prop)
    (hgood : ∀ i, z ≤ ((layer W D M i).card : ℝ) →
      θ / 200 * (layer W D M i).card ≤ (((layer W D M i).filter good).card : ℝ)) :
    θ ^ 2 / 3000 * d * s ≤ ∑ w ∈ W.filter good, (loadAt D M w : ℝ) := by
  refine le_trans ?_ (h.candidate_bound ht hθ hz good hgood)
  linarith only [mul_le_mul_of_nonneg_left hsmall hθ.le,
    (show (0 : ℝ) ≤ θ ^ 2 * d * s by positivity)]

end LinearArboricity.Cluster
