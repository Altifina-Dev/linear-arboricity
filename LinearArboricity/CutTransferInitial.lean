import LinearArboricity.CutTransferControls

/-!
Verifying the numerical bounds for controls in the actual stage.
-/

open Finset SimpleGraph Real
open scoped Classical

namespace LinearArboricity.Cycles.StageRanks

open Body LinearArboricity.Scale Payment Nibble Ranks

attribute [local instance 2500] pointDec rankDec

universe u

variable {k : ℕ} {V : Type u} [Fintype V] {I Y : Type u} [Fintype Y]
    {M : SimpleGraph V} {R : I → Fin k → Y → Finset V}
    {T : I → Payment.Task Y k} {i : I} {u v : Y} {c : Fin k} {x : V}
    {d n : ℕ} {q t : ℝ} {a : Fin n → I} {l r : Fin n → Y}

omit [Fintype Y] in
lemma Sites.token_count (b : Sites M R) (i : I) (c : Fin k) (S : Finset Y) :
    (((S.biUnion (R i c)).image (Sum.inr : V → Point V n)).card : ℝ) ≤ 2 * S.card := by
  refine le_trans (Nat.cast_le.mpr (card_image_le.trans card_biUnion_le)) ?_
  rw [Nat.cast_sum]
  exact (sum_le_sum (fun v _ ↦ (show ((R i c v).card : ℝ) ≤ 2 by
    exact_mod_cast b.bound i c v))).trans (by rw [sum_const,nsmul_eq_mul,mul_comm])

lemma Post.control_cap (b : Post T M R d q t) (s : StageSize d k q)
    (h : Lists (eligible T M R d) a l r) (ht : ∀ i v, ((T i).Q.degree v : ℝ) ≤ 4*q)
    (z : Index T) : ((controls T R a l r z).card : ℝ) ≤ 10 * sizes T q z := by
  have hp := s.positive.trans_le s.low
  rcases z with ⟨i,u|u|⟨c,u⟩|⟨c,w⟩⟩ <;> simp only [controls,sizes]
  · have hh : (incident a l r i u).card = (eligible T M R d i).degree u := by
      rw [← card_image_of_injOn (h.inj i u),h.image,card_neighborFinset_eq_degree]
    have he := (Nat.cast_le (α := ℝ)).mpr (degree_le_of_le (v := (u:Y)) (free_le T M R d i))
    refine le_trans (Nat.cast_le.mpr card_image_le) ?_
    rw [hh]
    linarith only [s.low,hp,he,b.free_cap s i u]
  · refine le_trans (Nat.cast_le.mpr (card_image_le.trans card_biUnion_le)) ?_
    rw [Nat.cast_sum]
    refine le_trans (sum_le_sum (fun c _ ↦ (show ((R i c u).card : ℝ) ≤ 2 by
      exact_mod_cast b.bound i c u))) ?_
    rw [sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin]
    linarith only [s.low,hp]
  · refine le_trans (b.token_count _ _ _) ?_
    rw [card_neighborFinset_eq_degree]
    linarith only [ht i u,hp]
  · refine le_trans (b.token_count _ _ _) ?_
    have he : (if w then (T i).A else (T i).B) ⊆ verts (T i).J := by
      split
      · exact (b.data i).left_sub
      · exact (b.data i).right_sub
    exact mul_le_mul (by norm_num) (Nat.cast_le.mpr (card_le_card he)) (Nat.cast_nonneg _)
      (by norm_num)

lemma Post.scale_cap (b : Post T M R d q t) (s : StageSize d k q) (z : Index T) :
    meanDegree d k ≤ sizes T q z ∧ 10 * sizes T q z ≤ exp (height d) := by
  have hp := s.positive.trans_le s.low
  have hm := s.cap.trans s.low
  have hk := (Nat.cast_le (α := ℝ)).mpr (s.small.trans s.large.dom)
  have he : meanDegree d k ≤ 2*q ∧ 10 * (2*q) ≤ exp (height d) := by
    exact ⟨by linarith only [hm,hp],le_trans (by linarith only [hk,s.high]) s.compare⟩
  rcases z with ⟨i,u|u|⟨c,u⟩|⟨c,w⟩⟩ <;> simp only [sizes]
  · exact he
  · exact he
  · exact he
  · exact ⟨s.side (b.data i).expander,(mul_le_mul (by norm_num)
      (Nat.cast_le.mpr (b.data i).expander.size) (Nat.cast_nonneg _) (by norm_num)).trans s.compare⟩

theorem Post.initial [Fintype I] (b : Post T M R d q t) (s : StageSize d k q)
    (h : Lists (eligible T M R d) a l r) (ht : ∀ i v, ((T i).Q.degree v : ℝ) ≤ 4*q) :
    Initial M (candidate M R a l r) (feeAt T d a l r) (controls T R a l r) (sizes T q)
      (height d) (meanDegree d k) (tau d) := by
  have hc := b.control_cap s h ht
  refine ⟨b.mate,b.separate h.toLabels,fun _ _ _ he ↦ b.ends he,
    fun j ↦ b.degree (h.distinct j) _,fun e ↦ b.label_weight (h.adj e.1),
    ?_,?_,fun z ↦ (b.scale_cap s z).1,hc,fun y ↦ (b.degree_cap s h y).trans s.k_large,
    b.occurs s a l r,fun z ↦ (hc z).trans (b.scale_cap s z).2⟩
  · rintro (j|x)
    · linarith only [(abs_le.mp (b.label_mean s h j)).2]
    · by_cases hx : ∃ i c u, x ∈ R i c u
      · obtain ⟨i,c,u,hx⟩ := hx
        linarith only [(abs_le.mp (b.token_mean s h hx)).2]
      · rw [not_used M a l r hx,sum_empty,zero_mul]
        exact add_nonneg s.mean_pos.le (div_nonneg s.mean_pos.le (pow_nonneg s.pos.le _))
  · rintro z (j|x) hy
    · linarith only [(abs_le.mp (b.label_mean s h j)).1]
    · obtain ⟨c,v,hv⟩ := local_index hy
      linarith only [(abs_le.mp (b.token_mean s h hv)).1]

end LinearArboricity.Cycles.StageRanks
