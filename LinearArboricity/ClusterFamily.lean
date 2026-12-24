import LinearArboricity.ClusterLayers

/-! The family of layers fed to Theorem 2.1, with the size and overlap bounds
required in Step 2 of v44 §2.4. Index clusters by members of a finite set R. -/

open scoped Classical
open Finset

namespace LinearArboricity.Cluster
universe u v

variable {V : Type u} [Fintype V] {I : Type v} {G : SimpleGraph V} {d : ℕ} {θ z : ℝ}
  {W : Finset V} {R : Finset I} {D : I → Finset V} {M : I → V → Finset V}
  {s : I → ℕ} {t : I → ℝ}

noncomputable def family (R : Finset I) (W : Finset V) (D : I → Finset V)
    (M : I → V → Finset V) (d : ℕ) (z : ℝ) : Finset (Finset V) :=
  (R.biUnion fun i => (range d).image (layer W (D i) (M i))).filter fun A => z ≤ (A.card : ℝ)

lemma family_overlap (hreg : G.IsRegularOfDegree d)
    (hsel : ∀ i ∈ R, Selected G W (D i) (M i) d (s i) θ (t i))
    (hdis : (R : Set I).PairwiseDisjoint D) (w : V) :
    ((family R W D M d z).filter fun A => w ∈ A).card ≤ d := by
  let L := fun i => (range (loadAt (D i) (M i) w)).image (layer W (D i) (M i))
  have hs : ((family R W D M d z).filter fun A => w ∈ A) ⊆ R.biUnion L := by
    intro A ha
    obtain ⟨hb, hw⟩ := mem_filter.mp ha
    obtain ⟨i, hi, hm⟩ := mem_biUnion.mp (mem_filter.mp hb).1
    obtain ⟨j, _, rfl⟩ := mem_image.mp hm
    exact mem_biUnion.mpr ⟨i, hi, mem_image.mpr ⟨j, mem_range.mpr (mem_filter.mp hw).2, rfl⟩⟩
  have hc : ∀ i ∈ R, (L i).card ≤ (G.neighborFinset w ∩ D i).card := by
    intro i hi
    have h1 := card_image_le (s := range (loadAt (D i) (M i) w))
      (f := layer W (D i) (M i))
    rw [card_range] at h1
    exact h1.trans ((hsel _ hi).load_bound w)
  have he : (R : Set I).PairwiseDisjoint fun i => G.neighborFinset w ∩ D i :=
    fun _ hi _ hj hne => (hdis hi hj hne).mono inter_subset_right inter_subset_right
  refine (card_le_card hs).trans (card_biUnion_le.trans ((sum_le_sum hc).trans ?_))
  rw [← card_biUnion he, ← hreg w, ← SimpleGraph.card_neighborFinset_eq_degree]
  apply card_le_card
  intro v hv
  obtain ⟨_, _, h⟩ := mem_biUnion.mp hv
  exact (mem_inter.mp h).1

lemma family_size (hreg : G.IsRegularOfDegree d)
    (hsel : ∀ i ∈ R, Selected G W (D i) (M i) d (s i) θ (t i))
    (hD : ∀ i ∈ R, (D i).card ≤ 2 * d)
    (hdeg : ∀ i ∈ R, ∀ v ∈ D i, 2 * degIn G W v ≤ d)
    {A : Finset V} (ha : A ∈ family R W D M d z) :
    A ⊆ W ∧ z ≤ (A.card : ℝ) ∧ A.card ≤ d ^ 2 := by
  obtain ⟨hb, hz⟩ := mem_filter.mp ha
  obtain ⟨i, hi, hm⟩ := mem_biUnion.mp hb
  obtain ⟨j, hj, rfl⟩ := mem_image.mp hm
  refine ⟨filter_subset _ _, hz, ?_⟩
  have h := hsel i hi
  have hw (w : V) (_ : w ∈ W) : loadAt (D i) (M i) w ≤ d := by
    rw [← hreg w, ← degIn_add_out G (D i) w]
    exact (h.load_bound w).trans (Nat.le_add_right _ _)
  have h1 := single_le_sum (f := fun k => (layer W (D i) (M i) k).card)
    (fun _ _ => Nat.zero_le _) hj
  rw [layer_sum hw, h.load_total] at h1
  have h2 : ∀ v ∈ D i, 2 * (M i v).card ≤ d := fun v hv =>
    (Nat.mul_le_mul_left 2 (card_le_card (h.edges v hv))).trans (hdeg i hi v hv)
  have h3 := sum_le_sum h2
  rw [← mul_sum, sum_const, smul_eq_mul] at h3
  nlinarith only [h1, h3, Nat.mul_le_mul_right d (hD i hi)]

/-- A receiver meeting its requirement on the one common family produces
enough candidates at every selected cluster. -/
theorem candidates_of_family (hreg : G.IsRegularOfDegree d)
    (hsel : ∀ i ∈ R, Selected G W (D i) (M i) d (s i) θ (t i))
    (hθ : 0 < θ) (hz : 0 < z) (good : V → Prop)
    (hgood : ∀ A ∈ family R W D M d z, θ / 200 * A.card ≤ ((A.filter good).card : ℝ))
    {i : I} (hi : i ∈ R) (ht : 0 < t i) (hsmall : z * t i ≤ θ * d * s i / 100) :
    θ ^ 2 / 3000 * d * s i ≤ ∑ w ∈ W.filter good, (loadAt (D i) (M i) w : ℝ) := by
  apply (hsel _ hi).candidate_count ht hθ hz.le hsmall good
  intro j hj
  apply hgood
  refine mem_filter.mpr ⟨mem_biUnion.mpr ⟨i, hi, mem_image.mpr ⟨j, mem_range.mpr ?_, rfl⟩⟩, hj⟩
  have hn := lt_of_lt_of_le hz hj
  obtain ⟨w, hw⟩ := card_pos.mp (show 0 < (layer W (D i) (M i) j).card by exact_mod_cast hn)
  have he := (mem_filter.mp hw).2.trans_le ((hsel _ hi).load_bound w)
  rw [← hreg w, ← degIn_add_out G (D i) w]
  exact he.trans_le (Nat.le_add_right _ _)

end LinearArboricity.Cluster
