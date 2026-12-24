import LinearArboricity.FullProbUniform

/-! Exchange of two elements in a uniformly sampled fixed-size set. -/

open Finset Real
open scoped Classical

namespace LinearArboricity.FullProb

open LocalLemma Sampling

variable {Ω : Type*} {S U : Finset Ω} {i j : Ω}

noncomputable def hit (i : Ω) (U : Finset Ω) : ℝ := if i ∈ U then 1 else 0
noncomputable def size (S U : Finset Ω) : ℝ := ((S ∩ U).card:ℝ)
noncomputable def exchange (i j : Ω) (U : Finset Ω) := U.map (Equiv.swap i j).toEmbedding

lemma sum_hits (S U : Finset Ω) : ∑ i ∈ S, hit i U = size S U := by
  simp [hit,size]

lemma insert_size (hi : i ∉ S) (U : Finset Ω) :
    size (insert i S) U = hit i U + size S U := by
  rw [← sum_hits,← sum_hits,sum_insert hi]

lemma mem_exchange {x : Ω} : x ∈ exchange i j U ↔ Equiv.swap i j x ∈ U := by
  rw [exchange,mem_map]
  constructor
  · rintro ⟨v,hv,rfl⟩
    simpa using hv
  · exact fun hx => ⟨_,hx,by simp⟩

lemma exchange_twice (i j : Ω) (U : Finset Ω) :
    exchange i j (exchange i j U) = U := by
  ext
  simp [mem_exchange]

lemma exchange_size (hi : i ∉ S) (hj : j ∉ U) :
    size S U ≤ size S (exchange i j U) := by
  unfold size
  refine Nat.cast_le.mpr (card_le_card ?_)
  intro x hx
  obtain ⟨hx,hu⟩ := mem_inter.mp hx
  refine mem_inter.mpr ⟨hx,mem_exchange.mpr ?_⟩
  rwa [Equiv.swap_apply_of_ne_of_ne (show x ≠ i by rintro rfl; contradiction)
    (show x ≠ j by rintro rfl; contradiction)]

variable [Fintype Ω] {k : ℕ}

noncomputable def lot (Ω : Type*) [Fintype Ω] (k : ℕ) :=
  univ.filter fun U : Finset Ω => U.card = k

lemma lot_nonempty (hk : k ≤ Fintype.card Ω) : (lot Ω k).Nonempty := by
  obtain ⟨U,_,he⟩ := exists_subset_card_eq
    (show k ≤ (univ:Finset Ω).card by rwa [card_univ])
  exact ⟨U,by simp [lot,he]⟩

lemma avg_swap (i j : Ω) (k : ℕ) (f : Finset Ω → ℝ) :
    average (lot Ω k) (fun U => f (exchange i j U)) = average (lot Ω k) f := by
  have hh (U) (h : U ∈ lot Ω k) : exchange i j U ∈ lot Ω k := by
    simpa [lot,exchange] using h
  rw [avg_sum,avg_sum]
  exact congrArg (· / ((lot Ω k).card:ℝ)) (sum_bij'
    (fun U _ => exchange i j U) (fun U _ => exchange i j U) hh hh
    (fun _ _ => exchange_twice _ _ _) (fun _ _ => exchange_twice _ _ _) (fun _ _ => rfl))

end LinearArboricity.FullProb
