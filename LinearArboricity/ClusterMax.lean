import LinearArboricity.ClusterSwap

/-!
# Termination of the exchanges in §2.4, Step 3

Maximize the sum of the odd-color counts over the admissible colorings.
Each exchange increases two counts by two. At each participating cluster
it changes one edge. The admissibility condition charges this change
against half the odd-color count, rounded down and capped at half the demand
rounded up.
-/

open scoped Classical
open Finset

namespace LinearArboricity.Cluster

universe u

variable {V : Type u} [Fintype V] {G : SimpleGraph V} {d q : ℕ} {θ γ ρ : ℝ}
  {S R : Finset (Pair V)} {D : Pair V → Finset V} {s : Pair V → ℕ}
  {M : Pair V → V → Finset V} {F B : Fin q → SimpleGraph V} {r : Fin q}

private structure Admissible (G : SimpleGraph V) (S R : Finset (Pair V)) (d : ℕ)
    (F B : Fin q → SimpleGraph V) (r : Fin q) : Prop where
  partition : Partitions (exterior G S) B
  receiver : B r = F r
  fixed : ∀ P ∈ S, P ∉ R → FixedAt B F P.1
  bound : ∀ P ∈ S, ∀ X ⊆ P.1, ∀ i,
    ∑ x ∈ X, (B i).degree x ≤ (∑ x ∈ X, (F i).degree x) +
      min ((need G S d P + 1) / 2) (oddCount B P.1 / 2)

private theorem maximize (c : Colored G S d θ γ D s M R F r)
    (hs : Selection G d θ (θ / 2) ρ S) :
    ∃ B, Admissible G S R d F B r ∧ Stuck B (remaining G S d D M R B r) := by
  let A := univ.filter (fun B ↦ Admissible G S R d F B r)
  have ha : F ∈ A := mem_filter.mpr ⟨mem_univ _, c.partition, rfl,
    fun _ _ _ ↦ .refl _ _, fun _ _ _ _ _ ↦ Nat.le_add_right _ _⟩
  let score (B : Fin q → SimpleGraph V) := ∑ P ∈ S, oddCount B P.1
  obtain ⟨B, hb, hmax⟩ := A.exists_max_image score ⟨F, ha⟩
  have had := (mem_filter.mp hb).2
  refine ⟨B, had, fun e he f hf hw ↦ ?_⟩
  by_contra! hbad
  have he' := mem_remaining.mp he
  have hf' := mem_remaining.mp hf
  obtain ⟨B', hp, hr, h₁, h₂, hfix, hcost⟩ :=
    swap c.toPlan hs had.partition he' hf' hw hbad.1 hbad.2
  have had' : Admissible G S R d F B' r := by
    refine ⟨hp, hr.trans had.receiver, fun P hP hn ↦ ?_, fun P hP X hX i ↦ ?_⟩
    · have hne : P ≠ e.part := fun h ↦ hn (h.symm ▸ he'.active)
      have hnf : P ≠ f.part := fun h ↦ hn (h.symm ▸ hf'.active)
      exact (hfix P hP hne hnf).trans (had.fixed P hP hn)
    · have hprev := had.bound P hP X hX i
      have hnext := hcost P hP X hX i
      by_cases hP₁ : P = e.part
      · subst P
        have := he'.deficient
        omega
      by_cases hP₂ : P = f.part
      · subst P
        have := hf'.deficient
        omega
      have hkeep := hfix P hP hP₁ hP₂
      have heq : ∑ x ∈ X, (B' i).degree x = ∑ x ∈ X, (B i).degree x :=
        sum_congr rfl fun _ hx ↦ hkeep.degree_eq (hX hx) i
      rw [heq, hkeep.odd_eq]
      exact hprev
  apply (hmax B' (mem_filter.mpr ⟨mem_univ _, had'⟩)).not_gt
  apply sum_lt_sum
  · intro P hP
    by_cases hP₁ : P = e.part
    · subst P
      omega
    by_cases hP₂ : P = f.part
    · subst P
      omega
    exact (hfix P hP hP₁ hP₂).odd_eq.ge
  · exact ⟨e.part, (c.active e.part he'.active).1, by omega⟩

private theorem Admissible.counts (a : Admissible G S R d F B r)
    {P : Pair V} (hp : P ∈ S) {X : Finset V} (hx : X ⊆ P.1) (i : Fin q) :
    ((∑ x ∈ X, (B i).degree x : ℕ) : ℝ) ≤
      ((∑ x ∈ X, (F i).degree x : ℕ) : ℝ) + need G S d P := by
  have := a.bound P hp X hx i
  exact_mod_cast (show ∑ x ∈ X, (B i).degree x ≤
    (∑ x ∈ X, (F i).degree x) + need G S d P by omega)

/-- A coloring with no remaining exchange, preserving all candidate counts
for the receiver and enough capacity for the subsequent moves. -/
theorem maximal_exchanges (c : Colored G S d θ γ D s M R F r)
    (h : Scales θ γ ρ d) (hs : Selection G d θ (θ / 2) ρ S) :
    ∃ B, AfterExchanges G S d θ γ D s M R B r ∧ Stuck B (remaining G S d D M R B r) ∧
      (∀ P ∈ S, P ∉ R → FixedAt B F P.1) ∧
      ∀ P ∈ R, ∀ i, (cutSize (B i) P.1 : ℝ) + need G S d P ≤ γ * d := by
  obtain ⟨B, ha, hst⟩ := maximize c hs
  refine ⟨B, ⟨c.toPlan, ha.partition, ?_, ?_⟩, hst, ha.fixed, ?_⟩
  · intro P hp hn i
    have hc := ha.counts hp (c.toPlan.subset hs hp) i
    have ht := h.need_threshold hs c.toPlan hp hn
    linarith only [hc, ht, c.local_bound P hp hn i, Nat.cast_nonneg (α := ℝ) (need G S d P)]
  · intro P hp
    rw [ha.receiver]
    exact c.candidates P hp
  · intro P hp i
    have hP := (c.active P hp).1
    have he : cutSize (B i) P.1 ≤ ∑ x ∈ P.1, (B i).degree x :=
      sum_le_sum fun _ _ ↦ card_le_card sdiff_subset
    have hc := (Nat.cast_le.mpr he).trans (ha.counts hP (Subset.refl _) i)
    have hγ := mul_le_mul_of_nonneg_right h.small (mul_nonneg h.positive.le (Nat.cast_nonneg d))
    linarith only [hc, hγ, c.occurrences P hP i, h.need_bound hs hP, h.additive]

end LinearArboricity.Cluster
