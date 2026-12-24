import LinearArboricity.BodyExtract

/-! The maximum spanning bipartite graph in §8.2. The spanning
vertex set is W. Graphs on the ambient type have isolated vertices
outside W. Counts inc count each edge twice. -/

open Finset SimpleGraph Real
open scoped Classical

namespace LinearArboricity.Body.Ratio

universe u

variable {V : Type u} [Fintype V] {H D : SimpleGraph V} {W : Finset V}

structure Maximum (H : SimpleGraph V) (W : Finset V) (D : SimpleGraph V) : Prop where
  cut : ∃ S, D = across (inside H W) S
  max : ∀ F ≤ H, (∃ S, Sides F S) → inc F W ≤ inc D W

lemma Maximum.sub (h : Maximum H W D) : D ≤ H := by
  obtain ⟨_,rfl⟩ := h.cut
  exact fun _ _ he => he.1.1

lemma Maximum.sides (h : Maximum H W D) : ∃ S, Sides D S := by
  obtain ⟨S,rfl⟩ := h.cut
  exact ⟨S,fun _ _ he => he.2⟩

lemma Maximum.half (h : Maximum H W D) : inc H W ≤ 2*inc D W := by
  obtain ⟨F,hF,hb,hc⟩ := bipartite H W
  exact hc.trans (Nat.mul_le_mul_left _ (h.max F hF hb))

lemma maximum_exists (H : SimpleGraph V) (W : Finset V) : ∃ D, Maximum H W D := by
  let B (S : Finset V) := across (inside H W) S
  obtain ⟨S,_,hs⟩ := exists_max_image univ (fun S => inc (B S) W) univ_nonempty
  refine ⟨B S,⟨S,rfl⟩,?_⟩
  rintro F hF ⟨T,ht⟩
  refine le_trans ?_ (hs T (mem_univ _))
  refine sum_le_sum fun v hv => card_le_card ?_
  intro u hu
  obtain ⟨ha,hu⟩ := mem_inter.mp hu
  have he := (mem_neighborFinset _ _ _).mp ha
  exact mem_inter.mpr ⟨(mem_neighborFinset _ _ _).mpr ⟨⟨hF he,hv,hu⟩,ht _ _ he⟩,hu⟩

lemma Maximum.local_half (h : Maximum H W D) {v : V} (hv : v ∈ W) :
    degIn H W v ≤ 2*degIn D W v := by
  obtain ⟨S,rfl⟩ := h.cut
  let T := if v ∈ S then S.erase v else insert v S
  let D := across (inside H W) S
  let F := across (inside H W) T
  have ht (x : V) (hx : x ≠ v) : x ∈ T ↔ x ∈ S := by
    unfold T
    split <;> simp [hx]
  have hv' : v ∈ T ↔ v ∉ S := by
    by_cases h : v ∈ S <;> simp [T,h]
  have hc : inc F (W.erase v) = inc D (W.erase v) := by
    refine sum_congr rfl fun x hx => ?_
    rw [degIn_as_sum,degIn_as_sum]
    refine sum_congr rfl fun y hy => ?_
    simp only [F,D,across,ht x (mem_erase.mp hx).1,ht y (mem_erase.mp hy).1]
    split_ifs <;> rfl
  have he : degIn H W v = degIn F (W.erase v) v + degIn D (W.erase v) v := by
    have hh : degIn H W v = degIn H (W.erase v) v := by
      rw [degIn_as_sum,degIn_as_sum,← sum_erase_add _ _ hv]
      simp
    rw [hh,degIn_as_sum,degIn_as_sum,degIn_as_sum,← sum_add_distrib]
    refine sum_congr rfl fun y hy => ?_
    simp only [F,D,across,inside,ht y (mem_erase.mp hy).1,hv',hv,(mem_erase.mp hy).2]
    by_cases ha : H.Adj y v <;> by_cases hy : y ∈ S <;> by_cases hz : v ∈ S <;> simp [ha,hy,hz]
  have hm : inc F W ≤ inc D W := h.max F (fun _ _ h => h.1.1) ⟨T,fun _ _ h => h.2⟩
  have hD := inc_insert D (notMem_erase v W)
  have hF := inc_insert F (notMem_erase v W)
  rw [insert_erase hv] at hD hF
  change degIn H W v ≤ 2*degIn D W v
  have hs := degIn_mono D (erase_subset v W) v
  omega

end LinearArboricity.Body.Ratio
