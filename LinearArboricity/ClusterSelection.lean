import LinearArboricity.ClusterBlock
import LinearArboricity.Extension

/-! Selection of edges and the lower bound (gtoW) in Step 1 of v44 §2.4. -/

open scoped Classical
open Finset Real

namespace LinearArboricity.Cluster
universe u

variable {V : Type u} [Fintype V] {G : SimpleGraph V} {d g s : ℕ} {θ ρ t : ℝ}
  {W U K D : Finset V} {S : Finset (Finset V × Finset V)}

lemma Block.select (b : Block G W K D d g s θ) (hθ : 0 < θ) (ht : θ < 1 / 10)
    (hdeg : ∀ w ∈ W, (degIn G D w : ℝ) < (1 - θ / 2) * d)
    (hstars : (stars G W D t).card < g) :
    ∃ M, Selected G W D M d s θ t := by
  let A := stars G W D t
  have he : ∀ v, ∃ E ⊆ G.neighborFinset v ∩ W, E.card = min s (degIn G W v) :=
    fun v => exists_subset_card_eq (s := G.neighborFinset v ∩ W) (min_le_right s (degIn G W v))
  choose E hE hc using he
  refine ⟨fun v => E v \ A, fun v _ => Subset.trans sdiff_subset (hE v),
    fun v _ => (card_le_card sdiff_subset).trans ((hc v).le.trans (min_le_left _ _)), ?_, ?_⟩
  · intro v _ w hw
    obtain ⟨hv, hn⟩ := mem_sdiff.mp hw
    exact lt_of_not_ge fun h => hn (mem_filter.mpr ⟨(mem_inter.mp (hE v hv)).2, h⟩)
  · have hA : (∑ w ∈ A, (degIn G D w : ℝ)) ≤ (g : ℝ) * ((1 - θ / 2) * d) := by
      have ha : (A.card : ℝ) ≤ g := by exact_mod_cast hstars.le
      refine le_trans ?_ (mul_le_mul_of_nonneg_right ha (mul_nonneg (by linarith only [ht])
        (Nat.cast_nonneg _)))
      have hu := sum_le_sum (s := A) (fun w hw => (hdeg w (mem_filter.mp hw).1).le)
      simpa using hu
    have hl : (∑ v ∈ D, (degIn G A v : ℝ)) ≤ (g : ℝ) * ((1 - θ / 2) * d) := by
      rw [← Nat.cast_sum, degree_sum_swap, Nat.cast_sum]
      exact hA
    have hh : (∑ v ∈ D, ((min s (degIn G W v) : ℕ) : ℝ)) ≤
        (∑ v ∈ D, ((E v \ A).card : ℝ)) + ∑ v ∈ D, (degIn G A v : ℝ) := by
      rw [← sum_add_distrib]
      apply sum_le_sum
      intro v _
      have hsub : E v ∩ A ⊆ G.neighborFinset v ∩ A :=
        inter_subset_inter (Subset.trans (hE v) inter_subset_left) (Subset.refl _)
      have hsum : min s (degIn G W v) ≤ (E v \ A).card + degIn G A v := by
        rw [← hc v, ← card_sdiff_add_card_inter (E v) A]
        exact Nat.add_le_add_left (card_le_card hsub) _
      exact_mod_cast hsum
    have hp : (0 : ℝ) ≤ θ * d * g := by positivity
    linarith only [b.initial_count, hl, hh, hp, mul_le_mul_of_nonneg_right b.large
      (Nat.cast_nonneg g)]

/-- The order deficit remaining after using all inter-cluster edges. -/
noncomputable def demand (G : SimpleGraph V) (d : ℕ) (C : Finset (Finset V)) (U : Finset V) :=
  (d + 1 - U.card) - (cutSize G U - cutSize (outsideClusters G {C.biUnion id}) U)

lemma free_eq_compl (S : Finset (Finset V × Finset V)) :
    free S = ((S.image Prod.fst).biUnion id)ᶜ := by
  ext x
  simp [mem_free]

lemma demand_le (hreg : G.IsRegularOfDegree d) {C : Finset (Finset V)} (hu : U ∈ C)
    (v : V) (hv : v ∈ U) : demand G d C U ≤ degIn G ((C.biUnion id)ᶜ) v := by
  let H := outsideClusters G {C.biUnion id}
  have hsub : U ⊆ C.biUnion id := fun _ h => mem_biUnion.mpr ⟨U, hu, h⟩
  have he : H.neighborFinset v \ U = G.neighborFinset v ∩ (C.biUnion id)ᶜ := by
    ext x
    simp only [mem_sdiff, mem_inter, mem_compl, SimpleGraph.mem_neighborFinset]
    constructor
    · exact fun h => ⟨h.1.1, h.1.2 _ (mem_singleton_self _) (hsub hv)⟩
    · intro h
      refine ⟨⟨h.1, ?_⟩, fun hx => h.2 (hsub hx)⟩
      intro A hA _
      obtain rfl := mem_singleton.mp hA
      exact h.2
  have hrest : ∑ x ∈ U.erase v, (H.neighborFinset x \ U).card ≤
      ∑ x ∈ U.erase v, (G.neighborFinset x \ U).card := by
    refine sum_le_sum fun x _ => card_le_card fun y hy => ?_
    obtain ⟨hx, hn⟩ := mem_sdiff.mp hy
    exact mem_sdiff.mpr ⟨(G.mem_neighborFinset x y).mpr ((H.mem_neighborFinset x y).mp hx).1, hn⟩
  have hsl : degIn G U v + 1 ≤ U.card := by
    have hs : G.neighborFinset v ∩ U ⊆ U.erase v := by
      intro x hx
      obtain ⟨hx', hu'⟩ := mem_inter.mp hx
      exact mem_erase.mpr ⟨((G.mem_neighborFinset v x).mp hx').ne.symm, hu'⟩
    exact (Nat.add_le_add_right (card_le_card hs) _).trans_eq (card_erase_add_one hv)
  have heq := (degIn_add_out G U v).trans (hreg v)
  change (d + 1 - U.card) - (cutSize G U - cutSize H U) ≤ _
  rw [cutSize, cutSize, ← add_sum_erase _ _ hv, ← add_sum_erase _ _ hv, he, degIn]
  omega

/-- Step 1. For each cluster with positive demand, either sufficiently many
stars exist or a large collection of selected edges avoids every star. -/
theorem Selection.step_one (hs : Selection G d θ (θ / 2) ρ S)
    (hreg : G.IsRegularOfDegree d) (hd : 0 < d) (hθ : 0 < θ) (ht : θ < 1 / 10)
    (hr : 12 * √ρ ≤ θ) (threshold : ℕ → ℝ)
    (hp : (U, K) ∈ S) (hg : 0 < demand G d (S.image Prod.fst) U) :
    ∃ D s, Block G (free S) K D d (demand G d (S.image Prod.fst) U) s θ ∧
      (demand G d (S.image Prod.fst) U ≤ (stars G (free S) D (threshold s)).card ∨
       ∃ M, Selected G (free S) D M d s θ (threshold s)) := by
  have hpart : Part G d θ (θ / 2) ρ U K := hs.part _ hp
  have hw : ∀ v ∈ U, demand G d (S.image Prod.fst) U ≤ degIn G (free S) v := by
    rw [free_eq_compl]
    exact demand_le hreg (mem_image.mpr ⟨(U, K), hp, rfl⟩)
  obtain ⟨D, s, b⟩ := exists_block hreg hd hθ ht hr hpart hg hw
  refine ⟨D, s, b, or_iff_not_imp_left.mpr fun h => b.select hθ ht ?_ (lt_of_not_ge h)⟩
  intro w hW
  have hu : D ⊆ U := Subset.trans b.subset hpart.subset
  exact lt_of_le_of_lt (by exact_mod_cast degIn_mono G hu w) (hs.outside w hW _ hp)

end LinearArboricity.Cluster
