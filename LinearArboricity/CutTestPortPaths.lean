import LinearArboricity.CutTransferRisk

/-!
For the exit and window tests in §11.2.1 the pairs are old paths.
Require marks at both ends, even at a permanent end. Such a mark is
only an auxiliary random bit. Thus any exit counted here is retained.
-/

open Finset SimpleGraph Real
open scoped Classical

namespace LinearArboricity.Cycles.StageRanks

open LinearArboricity.Scale Body Cut.Draw Sampling LocalLemma Ranks

variable {V : Type*} [Fintype V] {M : SimpleGraph V} {A : Finset (Sym2 V)}
    {p k : ℝ} {e : Sym2 V} {x : V}

noncomputable def pathEnds (A : Finset (Sym2 V)) := A.biUnion Sym2.toFinset

noncomputable def markedPairs (A : Finset (Sym2 V)) (f : V → Bool) :=
  A.filter fun e ↦ ∀ x ∈ e, f x = true

noncomputable def number (A : Finset (Sym2 V)) (f : V → Bool) : ℝ :=
  (markedPairs A f).card

lemma pair_reads (A : Finset (Sym2 V)) : Reads (number A) (pathEnds A) := by
  intro f g h
  have he : markedPairs A f = markedPairs A g := by
    refine filter_congr ?_
    intro e he
    exact forall_congr' fun x ↦ forall_congr' fun hx ↦ by
      rw [h _ (mem_biUnion.mpr ⟨e,he,Sym2.mem_toFinset.mpr hx⟩)]
  unfold number
  rw [he]

omit [Fintype V] in
lemma pair_size (A : Finset (Sym2 V)) : (pathEnds A).card ≤ A.card * 2 := by
  refine card_biUnion_le.trans ?_
  have he (e : Sym2 V) : e.toFinset.card ≤ 2 := by rw [Sym2.card_toFinset]; split <;> omega
  exact (sum_le_sum (fun e _ ↦ he e)).trans (by simp)

lemma pair_mean (ha : A ⊆ M.edgeFinset) (p : ℝ) :
    mean (weight (fun _ : V ↦ coin p)) (number A) = A.card * p^2 := by
  have he (e : Sym2 V) (he : e ∈ A) :
      mean (weight (fun _ : V ↦ coin p)) (fun f ↦ if ∀ x ∈ e, f x = true then 1 else 0) = p^2 := by
    induction e using Sym2.inductionOn with
    | _ y z =>
      have hh : M.Adj y z := mem_edgeFinset.mp (ha he)
      have hr (f : V → Bool) : (∀ x ∈ s(y,z), f x = true) ↔ f y = true ∧ f z = true := by
        simp [Sym2.mem_iff]
      simp_rw [hr]
      rw [mean_pair (p := fun _ : V ↦ coin p) (fun _ ↦ coin_sum _) hh.ne
        (fun a b ↦ if a = true ∧ b = true then 1 else 0)]
      simp [mean,coin,sq]
  have hn : number A = fun f ↦ ∑ e ∈ A, if ∀ x ∈ e, f x = true then (1:ℝ) else 0 := by
    funext f
    rw [← sum_filter]
    simp [number,markedPairs]
  rw [hn,Cut.mean_sum,← nsmul_eq_mul,← sum_const]
  exact sum_congr rfl he

lemma pair_lipschitz (ha : A ⊆ M.edgeFinset) (hm : ∀ x, M.degree x ≤ 1) :
    Changes (number A) (pathEnds A) (fun _ ↦ 1) := by
  intro x _ f g h
  have hs : (A.filter fun e ↦ x ∈ e).card ≤ 1 := by
    refine le_trans (card_le_card (filter_subset_filter _ ha)) ?_
    rw [← incidenceFinset_eq_filter,card_incidenceFinset_eq_degree]
    exact hm x
  have hn (f : V → Bool) :
      number A f = ∑ e ∈ A, if ∀ x ∈ e, f x = true then (1:ℝ) else 0 := by
    rw [← sum_filter]
    simp [number,markedPairs]
  rw [hn,hn,← sum_sub_distrib]
  have ht : ∑ e ∈ A, (if x ∈ e then (1:ℝ) else 0) ≤ 1 := by
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
    exact_mod_cast hs
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (fun e _ ↦ ?_)).trans ht)
  by_cases he : x ∈ e
  · rw [if_pos he]
    split_ifs <;> norm_num
  · have hh : (∀ y ∈ e, f y = true) ↔ ∀ y ∈ e, g y = true := by
      exact forall_congr' fun y ↦ forall_congr' fun hy ↦ by
        rw [h y (fun he' ↦ he (he' ▸ hy))]
    simp only [if_neg he,hh,sub_self,abs_zero,le_refl]

lemma pair_tail (ha : A ⊆ M.edgeFinset) (hm : ∀ x, M.degree x ≤ 1)
    (hp : 0 ≤ p) (hp' : p ≤ 1) (hk : (A.card : ℝ) ≤ k) :
    mean (weight (fun _ : V ↦ coin p)) (fun f ↦
      if p^2*k/2 < |number A f - A.card*p^2| then 1 else 0) ≤
      2 * exp (-(p^4*k/4)) := by
  have hc : ((pathEnds A).card : ℝ) ≤ 2*k := by
    refine le_trans (Nat.cast_le.mpr (pair_size A)) ?_
    push_cast
    linarith only [hk]
  have he : p^4*k/4 + (p^2)^2/8*(∑ _x ∈ pathEnds A, (1:ℝ)^2) ≤ p^2*(p^2*k/2) := by
    rw [sum_const,nsmul_eq_mul,one_pow,mul_one]
    linarith only [mul_le_mul_of_nonneg_left hc (by positivity : 0 ≤ p^4)]
  refine hoeffding_tail (fun _ ↦ coin_pos hp hp') (fun _ ↦ coin_sum _)
    (pair_reads A) (pair_lipschitz ha hm) (by positivity) he _ ?_
  intro f hf
  rw [pair_mean ha]
  exact hf.le

end LinearArboricity.Cycles.StageRanks
