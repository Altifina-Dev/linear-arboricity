import LinearArboricity.BodyScale

/-! A single extraction step and its properties. -/

open Finset SimpleGraph Real
open scoped Classical

namespace LinearArboricity.Body
universe u

variable {V : Type u} [Fintype V] {G H J D : SimpleGraph V} {U X Y W : Finset V}
    {d : ℕ} {v : V}

noncomputable def verts (J : SimpleGraph V) : Finset V := univ.filter (· ∈ J.support)

@[simp] lemma mem_verts : v ∈ verts J ↔ v ∈ J.support := by simp [verts]

lemma degree_out (hv : v ∉ verts J) : J.degree v = 0 :=
  Nat.eq_zero_of_not_pos fun h => hv (mem_verts.mpr ((J.degree_pos_iff_mem_support _).mp h))

def inside (D : SimpleGraph V) (U : Finset V) : SimpleGraph V where
  Adj x y := D.Adj x y ∧ x ∈ U ∧ y ∈ U
  symm _ _ h := ⟨h.1.symm, h.2.symm⟩
  loopless _ h := h.1.ne rfl

lemma inside_degree (D : SimpleGraph V) (hv : v ∈ U) :
    (inside D U).degree v = degIn D U v := by
  apply congrArg card
  ext y
  simp [inside, hv]

lemma inside_cut (D : SimpleGraph V) (hd : Disjoint X Y) (hu : X ∪ Y = U) :
    cutSize (inside D U) X = between D X Y := by
  subst U
  refine sum_congr rfl fun v hv => ?_
  unfold degIn
  congr 1
  ext y
  simp only [mem_sdiff, mem_inter, mem_neighborFinset, inside, mem_union]
  have h : y ∈ Y → y ∉ X := fun h => disjoint_right.mp hd h
  tauto

structure Expander (J : SimpleGraph V) (d : ℕ) : Prop where
  sides : ∃ X, Sides J X
  ne : (verts J).Nonempty
  size : (verts J).card ≤ n0 d
  degree : ∀ v ∈ verts J, floorDeg d ≤ J.degree v
  expand : ∀ X Y : Finset V, Disjoint X Y → X ∪ Y = verts J → X.card ≤ Y.card →
    rate d * X.card ≤ cutSize J X

/-- Absence of induced sets of large minimum degree implies the same
degeneracy bound for arbitrary subgraphs. -/
def LocalSparse (H : SimpleGraph V) (d : ℕ) : Prop :=
  ∀ W : Finset V, W.Nonempty → W.card ≤ n0 d → ∃ v ∈ W, (degIn H W v : ℝ) < cutoff d

lemma extract (h : Ready d) (hn : ¬ LocalSparse H d) : ∃ J ≤ H, Expander J d := by
  unfold LocalSparse at hn
  push_neg at hn
  obtain ⟨W, hw, hc, hh⟩ := hn
  obtain ⟨D, hl, ⟨Z, hz⟩, hb⟩ := bipartite H W
  have he : (W.card : ℝ) * cutoff d ≤ inc H W := by
    simpa [inc, between] using sum_le_sum (s := W) hh
  have hp : (0 : ℝ) < W.card := by exact_mod_cast card_pos.mpr hw
  have hav : cutoff d / 2 ≤ avg D W := by
    have hh' : (inc H W : ℝ) ≤ 2 * inc D W := by exact_mod_cast hb
    exact (le_div_iff₀ hp).mpr (by linarith only [hh', he])
  have ht : 0 ≤ 4 * rate d := mul_nonneg (by norm_num) h.rate_pos.le
  obtain ⟨U, b⟩ := exists_best D ht hw
  have hlog := (Real.log_le_log hp (show (W.card : ℝ) ≤ n0 d by exact_mod_cast hc)).trans h.size
  have hm : 2 * floorDeg d ≤ avg D U := by
    have hs := b.lower
    unfold score at hs
    linarith only [hav, hs, h.loss, h.floor_le, mul_le_mul_of_nonneg_left hlog ht]
  let J := inside D U
  have hdeg (x) (hx : x ∈ U) : floorDeg d ≤ J.degree x := by
    unfold J
    rw [inside_degree D hx]
    linarith only [hm, b.degree hx]
  have hu : verts J = U := by
    ext x
    rw [mem_verts]
    constructor
    · rintro ⟨y, he'⟩
      exact he'.2.1
    · intro hx
      exact (J.degree_pos_iff_mem_support _).mp (by exact_mod_cast h.floor_pos.trans_le (hdeg x hx))
  refine ⟨J, fun _ _ he' => hl he'.1, ⟨⟨Z, fun _ _ e => hz _ _ e.1⟩,
    hu.symm ▸ b.ne, ?_, ?_, ?_⟩⟩
  · rw [hu]
    exact (card_le_card b.sub).trans hc
  · rw [hu]
    exact hdeg
  · intro X Y hd hs hx
    rw [hu] at hs
    rw [inside_cut D hd hs]
    linarith only [b.expand hd hs hx]

end LinearArboricity.Body
