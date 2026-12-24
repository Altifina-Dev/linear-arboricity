import LinearArboricity.WaitingStripLabels

/-! Side differences incurred by cutting a link at a hub. Every intact
link cancels and each cut can change the total by at most two. -/

open Finset
open scoped Classical

namespace LinearArboricity.Terminal.Links
open Signs

variable {V E : Type*} {g : Ends E V} {c : Ends E Bool}
    {X Y S R F : Finset E} {r : ℕ} {u v : V} {e f : E} {s : E → Bool}
    {hub : V → Prop}

section
variable (h : ∀ v, hub v → ∑ e ∈ S, contribution g c v e (s e) = 0)
    (x : V → (from_signs g c S s hub h).Choice)

abbrev PositiveAt (v : V) := ↥((from_signs g c S s hub h).left v)

noncomputable def mate (v : V) :
    PositiveAt h v ≃ ↥((from_signs g c S s hub h).right v) :=
  ((x v) v).trans ((from_signs g c S s hub h).matchTo v)

lemma mate_pair (v : V) (a : PositiveAt h v) :
    (from_signs g c S s hub h).pair v (x v) a.val (mate h x v a).val :=
  .inl ⟨a,rfl,rfl⟩

lemma distrib (hv : hub v) (f : Dart E → ℤ) :
    ∑ a ∈ endsAt g S v, f a = ∑ a : PositiveAt h v, (f a.val + f (mate h x v a).val) := by
  let W := from_signs g c S s hub h
  have he : W.left v ∪ W.right v = endsAt g S v := by
    ext d
    simp [W,from_signs,hv]
    tauto
  rw [← he,sum_union (W.disjoint v),sum_add_distrib,← sum_attach,← sum_attach (W.right v)]
  have hu := (mate h x v).sum_comp (fun b => f b.val)
  rw [hu]
  rfl

lemma side_cost (hv : hub v)
    (cut : Finset (PositiveAt h v)) (z : E → Bool)
    (hz : ∀ a : PositiveAt h v, a ∉ cut → z a.val.1 = z (mate h x v a).val.1) :
    |∑ e ∈ S, contribution g c v e (s e == z e)| ≤ 2*(cut.card:ℤ) := by
  let w (a : Dart E) := if positive c (fun e => s e == z e) a then (1:ℤ) else -1
  let F (a : PositiveAt h v) := w a.val + w (mate h x v a).val
  have hw (a : Dart E) : w a = if positive c s a then value (z a.1) else -value (z a.1) := by
    cases hi : c a.1 a.2 <;> cases hj : s a.1 <;> cases hk : z a.1 <;>
      simp [w,positive,hi,hj,hk,value]
  have hs : ∑ a, F a = ∑ a ∈ cut, F a := by
    symm
    refine sum_subset (subset_univ _) ?_
    intro a _ ha
    have hp : positive c s a.val := by
      have hh := a.property
      simp only [from_signs,mem_filter] at hh
      exact hh.2
    have hn : ¬positive c s (mate h x v a).val := by
      have hh := (mate h x v a).property
      simp only [from_signs,mem_filter] at hh
      exact hh.2
    simp only [F,hw,if_pos hp,if_neg hn,hz a ha,add_neg_cancel]
  rw [← end_sum]
  change |∑ a ∈ endsAt g S v, w a| ≤ _
  rw [distrib h x hv w]
  change |∑ a, F a| ≤ _
  rw [hs]
  refine le_trans (abs_sum_le_sum_abs _ _) ?_
  have hb (a : PositiveAt h v) (_ : a ∈ cut) : |F a| ≤ 2 := by
    unfold F w
    split_ifs <;> decide
  simpa [mul_comm] using sum_le_sum hb

end
end LinearArboricity.Terminal.Links
