import LinearArboricity.WaitingTraceWindow

/-! A trace may hide a different set of signs for each candidate cycle.
Group candidates by their code. After the revealed signs are fixed,
all realizable candidates in a group prescribe the same hidden signs. -/

open Finset
open scoped Classical

namespace LinearArboricity.Terminal.Trace
open LocalLemma Sampling

variable {F I C : Type*} [Fintype F] {s : ℕ} {B : Finset I}
    {E : I → (F → Bool) → Prop} {H : I → Finset F}

noncomputable def fair (_ : F) := coin (1/2)

omit [Fintype F] in
lemma fair_sum (f : F) : ∑ b, fair f b = 1 := coin_sum _

omit [Fintype F] in
lemma fair_pos (f : F) (b : Bool) : 0 ≤ fair f b :=
  coin_pos (by norm_num) (by norm_num) _

lemma pos (x : F → Bool) : 0 ≤ weight fair x :=
  prod_nonneg fun _ _ => fair_pos _ _

omit [Fintype F] in
lemma specified (f : F) (b : Bool) :
    mean (fair f) (event fun c => c = b) ≤ 1/2 := by
  cases b <;> norm_num [mean,event,fair,coin,Fintype.sum_bool]

lemma conditional (x : F → Bool) (hs : ∀ i ∈ B, s ≤ (H i).card)
    (hu : ∀ i ∈ B, ∀ j ∈ B, ∀ y, E i (mix (H i) x y) → E j (mix (H j) x y) → i = j)
    (he : ∀ i ∈ B, ∀ j ∈ B, ∀ y z, E i (mix (H i) x y) → E j (mix (H j) x z) →
      ∀ f ∈ H i, z f = y f) :
    mean (weight fair) (fun y => ∑ i ∈ B, event (E i) (mix (H i) x y)) ≤ (1/2)^s := by
  by_cases hh : ∃ i ∈ B, ∃ y, E i (mix (H i) x y)
  · obtain ⟨i,hi,y,hy⟩ := hh
    refine le_trans ?_ (independent_pairs fair_pos fair_sum (by norm_num : (0 : ℝ) ≤ 1/2)
      (by norm_num) (hs i hi) (fun f c => c = y f) (fun f _ => specified f _))
    refine mean_le pos fun z => ?_
    by_cases hz : ∃ j ∈ B, E j (mix (H j) x z)
    · obtain ⟨j,hj,hz⟩ := hz
      rw [sum_eq_single_of_mem j hj]
      · simp only [event,if_pos hz,if_pos (he i hi j hj y z hy hz),le_refl]
      · intro k hk hkj
        exact if_neg fun hk' => hkj (hu k hk j hj z hk' hz)
    · push Not at hz
      have heq : (∑ i ∈ B, event (E i) (mix (H i) x z)) = 0 :=
        sum_eq_zero fun k hk => if_neg (hz k hk)
      rw [heq]
      exact event_nn _ _
  · push Not at hh
    have hz (y) : (∑ i ∈ B, event (E i) (mix (H i) x y)) = 0 :=
      sum_eq_zero fun i hi => if_neg (hh i hi y)
    simp_rw [hz]
    rw [mean_const (weight_sum fair_sum)]
    positivity

lemma group (hs : ∀ i ∈ B, s ≤ (H i).card)
    (hu : ∀ i ∈ B, ∀ j ∈ B, ∀ x y, E i (mix (H i) x y) → E j (mix (H j) x y) → i = j)
    (he : ∀ i ∈ B, ∀ j ∈ B, ∀ x y z, E i (mix (H i) x y) → E j (mix (H j) x z) →
      ∀ f ∈ H i, z f = y f) :
    ∑ i ∈ B, mean (weight fair) (event (E i)) ≤ (1/2)^s := by
  let X := fun x y i => event (E i) (mix (H i) x y)
  have heq : ∑ i ∈ B, mean (weight fair) (event (E i)) =
      mean (weight fair) (fun x => mean (weight fair) (fun y => ∑ i ∈ B, X x y i)) := by
    simp_rw [Cut.mean_sum]
    exact sum_congr rfl fun i _ => (mean_mix fair_sum (H i) (event (E i))).symm
  rw [heq, ← mean_const (weight_sum (p := (fair : F → Bool → ℝ)) fair_sum) ((1/2)^s)]
  exact mean_le pos fun x => conditional x hs (fun i hi j hj => hu i hi j hj x)
    (fun i hi j hj => he i hi j hj x)

end LinearArboricity.Terminal.Trace
