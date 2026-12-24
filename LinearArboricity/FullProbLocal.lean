import LinearArboricity.FullProbConcrete

/-! Lemma 3.5 on arbitrary outcomes. Each variable carries its own
input set. The positive part of every block slack is at most one,
so we never require moments of order greater than one. -/

open Finset Real
open scoped Classical

namespace LinearArboricity.FullProb

open LocalLemma Sampling

variable {Ω ι K J : Type*} [Fintype K] {X : ι → Ω → ℝ} {read : ι → Finset J}
    (P : Inputs Ω J) (g : ι → K)

omit [Fintype K] in
lemma unit_slack (hx : ∀ i x, 0 ≤ X i x) (s : Finset ι) (x : Ω) (k : K) :
    0 ≤ slack g X s x k ∧ slack g X s x k ≤ 1 := by
  refine ⟨le_max_right _ _,max_le (sub_le_self 1 ?_) zero_le_one⟩
  exact sum_nonneg fun i _ => by split; exact hx i x; exact le_rfl

lemma score_reads (hx : ∀ i x, 0 ≤ X i x) (hr : ∀ i, P.rv (read i) (X i))
    {A : Finset J} {s : Finset ι} (hs : ∀ i ∈ s, read i ⊆ A) :
    P.rv A (score g X s) := by
  have hh (k : K) : P.rv A (fun x => slack g X s x k) := by
    let Y (i : ι) (x : Ω) := if g i = k then X i x else 0
    have hu (i) (hi : i ∈ s) : P.rv A (Y i) := by
      by_cases he : g i = k
      · simpa only [Y,if_pos he] using P.widen (hs i hi) (hr i)
      · simpa only [Y,if_neg he] using P.const A 0
    exact P.part (P.sub (P.const A 1) (P.add_up hu).1)
  suffices h : ∀ B : Finset K, P.rv A (fun x => ∏ k ∈ B, slack g X s x k) from h univ
  intro B
  induction B using Finset.induction_on with
  | empty => simpa only [prod_empty] using P.const A 1
  | @insert k B hk ih =>
    simp only [prod_insert hk, mul_comm (slack g X s _ k)]
    exact P.mul ih (hh k) (fun x => unit_slack g hx _ _ _)

variable [Fintype ι] [Fintype J]

noncomputable def neighbors (g : ι → K) (read : ι → Finset J) (j : ι) :=
  univ.filter fun i => i ≠ j ∧ (g i = g j ∨ ¬ Disjoint (read i) (read j))

theorem local_for_sums (hx : ∀ i x, 0 ≤ X i x) (hr : ∀ i, P.rv (read i) (X i))
    (β : ι → ℝ) (hb : ∀ i, 0 ≤ β i ∧ β i < 1)
    (hp : ∀ i, P.E (X i) ≤ β i * ∏ j ∈ neighbors g read i, (1-β j)) :
    ∃ x, ∀ k, (∑ i with g i = k, X i x) < 1 := by
  let N := neighbors g read
  let f (s : Finset ι) := P.E (score g X s)
  have hc (s : Finset ι) : P.rv univ (score g X s) :=
    score_reads P g hx hr (fun _ _ => subset_univ _)
  have hn (s : Finset ι) : 0 ≤ f s := P.nonneg (hc s) (score_nonneg g X _)
  have h₀ : f ∅ = 1 := by
    refine Eq.trans (congrArg P.E ?_) (P.norm 1)
    ext x
    simp [score,slack]
  have step (s : Finset ι) (j : ι) (hj : j ∉ s) :
      f s - f (insert j s) ≤ P.E (X j) * f (s \ N j) := by
    let t := s \ N j
    have he (i) (hi : i ∈ t) : g i ≠ g j ∧ Disjoint (read i) (read j) := by
      have hh := (mem_sdiff.mp hi).2
      have hne : i ≠ j := fun e => hj (e ▸ (mem_sdiff.mp hi).1)
      simpa [N,neighbors,hne] using hh
    have ha : P.rv (univ \ read j) (score g X t) :=
      score_reads P g hx hr (fun i hi v hv =>
        mem_sdiff.mpr ⟨mem_univ _,disjoint_left.mp (he i hi).2 hv⟩)
    have hd : Disjoint (read j) (univ \ read j) :=
      disjoint_left.mpr fun _ h h' => (mem_sdiff.mp h').2 h
    obtain ⟨h₁,h₂⟩ := P.factor hd (hr j) ha
    refine le_trans ?_ h₂.le
    rw [← P.subtract (hc s) (hc (insert j s))]
    exact P.mono (P.sub (hc s) (hc (insert j s))) (P.widen (subset_univ _) h₁)
      (score_step g X hx s t j hj sdiff_subset (fun i hi => (he i hi).1))
  have h := nested β (fun i => P.E (X i)) N f hb hp hn step univ ∅ (empty_subset _)
  have hpos : 0 < f univ := lt_of_lt_of_le
    (mul_pos (prod_pos fun i _ => sub_pos.mpr (hb i).2) (by rw [h₀]; exact one_pos)) h
  by_contra! hfail
  refine hpos.not_ge ((P.mono (hc univ) (P.const univ 0) ?_).trans_eq (P.norm 0))
  intro x
  obtain ⟨k,hk⟩ := hfail x
  rw [sum_filter] at hk
  have hz : slack g X univ x k = 0 := max_eq_right (sub_nonpos.mpr hk)
  exact (prod_eq_zero (mem_univ k) hz).le

end LinearArboricity.FullProb
