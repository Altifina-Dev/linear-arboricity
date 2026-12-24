import LinearArboricity.WaitingPermissions

/-! Independent choices on pairs and single edges in the graph of trial
components. Each edge has marginal probability p of being kept. -/

open Finset Real
open scoped Classical

namespace LinearArboricity.Terminal
open LocalLemma Sampling

variable {V E : Type*} [Fintype E] {F S : Finset E} {r : E → V} {m : E → E}
    {p a t u H : ℝ} {w : E → ℝ}

noncomputable def slot (m : E → E) (i : E) :=
  decide (Fintype.equivFin E i ≤ Fintype.equivFin E (m i))

noncomputable def key (m : E → E) (i : E) := if slot m i then i else m i

noncomputable def kept (m : E → E) (x : E → Option Bool) :=
  univ.filter (fun i => x (key m i) = some (slot m i))

noncomputable def pairLaw (p : ℝ) : Option Bool → ℝ
  | none => 1 - 2*p
  | some _ => p

lemma pair_law_pos (hp : 0 ≤ p) (hp' : p ≤ 1/2) (z : Option Bool) : 0 ≤ pairLaw p z := by
  cases z <;> simp only [pairLaw] <;> linarith

lemma pair_law_sum (p : ℝ) : ∑ z, pairLaw p z = 1 := by
  rw [Fintype.sum_option, Fintype.sum_bool]
  simp only [pairLaw]
  ring

omit [Fintype E] in
lemma Pairing.invol (h : Pairing F r m) (i : E) : m (m i) = i := by
  by_cases hi : i ∈ F
  · exact h.twice i hi
  · rw [h.outside _ hi, h.outside _ hi]

lemma Pairing.slot (h : Pairing F r m) {i : E} (hi : m i ≠ i) :
    Terminal.slot m (m i) = !Terminal.slot m i := by
  have hn := (Fintype.equivFin E).injective.ne hi
  unfold Terminal.slot
  rw [h.invol]
  rcases lt_or_gt_of_ne hn with hl | hl
  · simp [hl.le,not_le.mpr hl]
  · simp [hl.le,not_le.mpr hl]

lemma Pairing.exclude (h : Pairing F r m) (x : E → Option Bool)
    (i : E) (hi : i ∈ kept m x) (hne : m i ≠ i) : m i ∉ kept m x := by
  have he : key m (m i) = key m i := by
    unfold key
    rw [h.slot hne, h.invol]
    cases Terminal.slot m i <;> rfl
  intro hh
  have h1 := (mem_filter.mp hi).2
  have h2 := (mem_filter.mp hh).2
  rw [he, h.slot hne, h1] at h2
  cases heq : Terminal.slot m i <;> simp [heq] at h2

lemma Pairing.fiber (h : Pairing F r m) (S : Finset E) (e : E) :
    (S.filter fun i => key m i = e).card ≤ 2 := by
  have hs : (S.filter fun i => key m i = e) ⊆ {e, m e} := by
    intro i hi
    have hh := (mem_filter.mp hi).2
    unfold key at hh
    split at hh
    · exact mem_insert.mpr (.inl hh)
    · rw [← hh, h.invol]
      exact mem_insert_of_mem (mem_singleton_self _)
  exact (card_le_card hs).trans ((card_insert_le _ _).trans (by simp))

noncomputable def kept_weight (m : E → E) (S : Finset E) (w : E → ℝ)
    (x : E → Option Bool) := ∑ e ∈ S, if e ∈ kept m x then w e else 0

lemma kept_mean (m : E → E) (S : Finset E) (w : E → ℝ) (p : ℝ) :
    mean (weight (fun _ : E => pairLaw p)) (kept_weight m S w) = p * ∑ e ∈ S, w e := by
  unfold kept_weight
  rw [Cut.mean_sum, mul_sum]
  refine sum_congr rfl fun e _ => ?_
  simp only [kept, mem_filter, mem_univ, true_and]
  rw [mean_coordinate (p := fun _ : E => pairLaw p) (fun _ => pair_law_sum _) (key m e)
    (fun z => if z = some (slot m e) then w e else 0)]
  simp [mean,pairLaw]

lemma kept_read (m : E → E) (S : Finset E) (w : E → ℝ) :
    Reads (kept_weight m S w) (S.image (key m)) := by
  intro x y he
  refine sum_congr rfl fun e hi => ?_
  simp only [kept, mem_filter, he _ (mem_image_of_mem _ hi)]

end LinearArboricity.Terminal
