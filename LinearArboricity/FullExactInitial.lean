import LinearArboricity.FullStrictTriples

/-! Initial data of the simultaneous matching with any admissible
restriction on the labels. Give the incident labels scale q, leaving
room to count excluded edges when enlarging the index set later. -/

open Finset SimpleGraph Real
open scoped Classical

namespace LinearArboricity.Cycles.StageRanks

open Cut Cut.Draw Body LinearArboricity.Scale Payment Nibble Ranks

attribute [local instance 2500] pointDec rankDec

universe u

variable {k : ℕ} {V : Type u} [Fintype V] {I Y : Type u} [Fintype Y]
    {M : SimpleGraph V} {R : I → Fin k → Y → Finset V}
    {T : I → Payment.Task Y k} {i : I} {u v : Y} {c : Fin k} {x : V}
    {d n : ℕ} {q t : ℝ} {a : Fin n → I} {l r : Fin n → Y}

variable {Q : I → SimpleGraph Y}

noncomputable def filteredSizes (T : I → Payment.Task Y k) (q : ℝ) : Index T → ℝ
  | ⟨_,.inl _⟩ => q
  | ⟨i,.inr z⟩ => sizes T q ⟨i,.inr z⟩

lemma filteredSizes_le (s : StageSize d k q) (z : Index T) :
    filteredSizes T q z ≤ sizes T q z := by
  rcases z with ⟨i,u|u⟩
  · change q ≤ 2*q
    linarith only [s.positive,s.low]
  · exact le_rfl

lemma Post.filtered_scale (b : Post T M R d q t) (s : StageSize d k q) (z : Index T) :
    meanDegree d k ≤ filteredSizes T q z := by
  rcases z with ⟨i,u|u⟩
  · exact s.cap.trans s.low
  · exact (b.scale_cap s ⟨i,.inr u⟩).1

lemma Post.filtered_control_cap (b : Post T M R d q t) (s : StageSize d k q)
    (f : LabelFilter T M R d Q) (h : Lists Q a l r) (ht : ∀ i v, ((T i).Q.degree v : ℝ) ≤ 4*q)
    (z : Index T) : ((controls T R a l r z).card : ℝ) ≤ 10 * filteredSizes T q z := by
  have hp := s.positive.trans_le s.low
  rcases z with ⟨i,u|u|⟨c,u⟩|⟨c,w⟩⟩ <;> simp only [controls,filteredSizes,sizes]
  · have hh : (incident a l r i u).card = (Q i).degree u := by
      rw [← card_image_of_injOn (h.inj i u),h.image,card_neighborFinset_eq_degree]
    have he := (Nat.cast_le (α := ℝ)).mpr (degree_le_of_le (v := (u:Y)) ((f.sub i).trans (free_le T M R d i)))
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

theorem Post.filtered_initial [Fintype I] (b : Post T M R d q t) (s : StageSize d k q)
    (f : LabelFilter T M R d Q) (h : Lists Q a l r) (ht : ∀ i v, ((T i).Q.degree v : ℝ) ≤ 4*q) :
    Initial M (candidate M R a l r) (feeAt T d a l r) (controls T R a l r) (filteredSizes T q)
      (height d) (meanDegree d k) (tau d) := by
  have hc := b.filtered_control_cap s f h ht
  refine ⟨b.mate,b.separate h.toLabels,fun _ _ _ he ↦ b.ends he,
    fun j ↦ b.degree (h.distinct j) _,fun e ↦ b.label_weight (f.sub _ (h.adj e.1)),
    ?_,?_,fun z ↦ b.filtered_scale s z,hc,fun y ↦ (b.filtered_cap s f h y).trans s.k_large,
    b.occurs s a l r,fun z ↦ (hc z).trans ((mul_le_mul_of_nonneg_left
      (filteredSizes_le s z) (by norm_num : (0:ℝ) ≤ 10)).trans (b.scale_cap s z).2)⟩
  · rintro (j|x)
    · linarith only [(abs_le.mp (b.filtered_label_mean s f h j)).2]
    · by_cases hx : ∃ i c u, x ∈ R i c u
      · obtain ⟨i,c,u,hx⟩ := hx
        linarith only [(abs_le.mp (b.filtered_token_mean s f h hx)).2]
      · rw [not_used M a l r hx,sum_empty,zero_mul]
        exact add_nonneg s.mean_pos.le (div_nonneg s.mean_pos.le (pow_nonneg s.pos.le _))
  · rintro z (j|x) hy
    · linarith only [(abs_le.mp (b.filtered_label_mean s f h j)).1]
    · obtain ⟨c,v,hv⟩ := local_index hy
      linarith only [(abs_le.mp (b.filtered_token_mean s f h hv)).1]

end LinearArboricity.Cycles.StageRanks
