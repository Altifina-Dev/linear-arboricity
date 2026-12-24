import LinearArboricity.CutTestPortTotals
import LinearArboricity.CutTransferMarkChecks

/-!
The scalar tests for (T1) and (T4) as a family of events using the same
independent port choices.
-/

open Finset SimpleGraph Real
open scoped Classical

namespace LinearArboricity.Cycles.StageRanks

open Cut Cut.Draw Body LinearArboricity.Scale Payment Nibble Ranks

attribute [local instance 2500] pointDec rankDec

universe u

variable {k : ℕ} {V : Type u} [Fintype V] {I Y : Type*} [Fintype Y]
    {M : SimpleGraph V} {R : I → Fin k → Y → Finset V}
    {T : I → Payment.Task Y k} {i : I} {u v : Y} {c : Fin k} {x : V}
    {d n : ℕ} {q t : ℝ} {a : Fin n → I} {l r : Fin n → Y}

abbrev LocalSum (T : Payment.Task Y k) :=
  ↥(verts T.J) ⊕ Fin k ⊕ (Fin k × Bool × (Bool ⊕ ↥(verts T.J)))

abbrev SumQuery (T : I → Payment.Task Y k) := Σ i, LocalSum (T i)

noncomputable def coefficient (T : Payment.Task Y k) (d : ℕ) (w : Bool) (v : Y) :=
  if w then 1/share d T.J v else 1

noncomputable def sumEvents (T : I → Payment.Task Y k) (R : I → Fin k → Y → Finset V)
    (X : Finset Y) (d : ℕ) (t : ℝ) : SumQuery T → Cut.Draw.Task V
  | ⟨i,.inl u⟩ => totalTest (fun c ↦ R i c u) univ (fun _ ↦ 1) d k
  | ⟨i,.inr (.inl c)⟩ => totalTest (R i c) (X ∩ verts (T i).J) (fun _ ↦ 1) d (verts (T i).J).card
  | ⟨i,.inr (.inr (c,w,.inl b))⟩ => totalTest (R i c) (if b then (T i).A else (T i).B)
      (coefficient (T i) d w) d (verts (T i).J).card
  | ⟨i,.inr (.inr (c,w,.inr u))⟩ => totalTest (R i c) ((T i).Q.neighborFinset u)
      (coefficient (T i) d w) d t

variable {X : Finset Y}

omit [Fintype V] in
lemma local_sum {z : SumQuery T} (hx : x ∈ (sumEvents T R X d t z).scope) :
    ∃ c v, x ∈ R z.1 c v := by
  rcases z with ⟨i,u|c|⟨c,w,u|v⟩⟩ <;>
    simp only [sumEvents,totalTest] at hx <;>
    obtain ⟨j,_,hj⟩ := mem_biUnion.mp hx <;>
    exact ⟨_,_,hj⟩

lemma StageSize.sum_queries (s : StageSize d k q) (b : (T i).Shape d) :
    (Fintype.card (LocalSum (T i)) : ℝ) ≤ (n0 d:ℝ)^3 := by
  have hn := s.large.bounds.large
  have hk := (Nat.cast_le (α := ℝ)).mpr (s.small.trans s.large.dom)
  have hj := (Nat.cast_le (α := ℝ)).mpr b.expander.size
  have hh := mul_le_mul hk hj (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have ho : (1:ℝ) ≤ n0 d := by linarith only [hn]
  have hs := le_self_pow₀ ho (by decide : 2 ≠ 0)
  have hm := mul_le_mul_of_nonneg_right hn (sq_nonneg (n0 d:ℝ))
  simp only [LocalSum,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool,
    Fintype.card_coe,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
  linarith only [hk,hj,hh,hs,hm,ho]

lemma Post.sum_col [Fintype I] (b : Post T M R d q t) (s : StageSize d k q) (X : Finset Y) (x : V) :
    ((univ.filter fun z ↦ x ∈ (sumEvents T R X d t z).scope).card : ℝ) ≤ (n0 d:ℝ)^3 := by
  let S := univ.filter fun z ↦ x ∈ (sumEvents T R X d t z).scope
  by_cases h : S.Nonempty
  · obtain ⟨z,hz⟩ := h
    let e : LocalSum (T z.1) → SumQuery T := fun j ↦ ⟨z.1,j⟩
    have hs : S ⊆ univ.image e := by
      intro w hw
      obtain ⟨_,_,hx⟩ := local_sum (mem_filter.mp hz).2
      obtain ⟨_,_,hy⟩ := local_sum (mem_filter.mp hw).2
      have hh := (b.unique _ _ _ _ _ _ _ hx hy).1
      rcases z with ⟨i,j⟩
      rcases w with ⟨u,v⟩
      change i = u at hh
      subst u
      exact mem_image.mpr ⟨v,mem_univ _,rfl⟩
    exact le_trans (Nat.cast_le.mpr (((card_le_card hs).trans card_image_le).trans_eq card_univ))
      (s.sum_queries (T := T) (b.data z.1))
  · change (S.card : ℝ) ≤ _
    rw [not_nonempty_iff_eq_empty.mp h,card_empty,Nat.cast_zero]
    positivity

lemma StageSize.lower_rows (s : StageSize d k q) :
    L3 d ^ 100 ≤ L4 d :=
  (pow_le_pow_right₀ (by linarith only [s.three] : 1 ≤ L3 d)
    (by decide : 100 ≤ 5000)).trans s.large.sizes.three_le

lemma StageSize.lower_vertices (s : StageSize d k q) {J : SimpleGraph Y} (h : Expander J d) :
    L3 d ^ 100 ≤ (verts J).card := by
  refine s.lower_rows.trans (le_trans ?_ h.order)
  rw [floorDeg,le_div_iff₀ (pow_pos s.large.regular.pos _)]
  have he := (pow_le_pow_right₀ s.large.regular.one
    (by decide : 12 ≤ 5000)).trans s.large.separate
  refine le_trans (mul_le_mul_of_nonneg_left he s.large.pos.le) ?_
  rw [← sq]
  exact (pow_le_pow_right₀ s.large.one (by decide : 2 ≤ 5000)).trans s.large.sizes.four_le

omit [Fintype Y] in
lemma Sites.rows (b : Sites M R) (i : I) (c : Fin k) : Cells (R i c) :=
  ⟨b.bound _ _,fun _ _ _ a a' ↦ (b.unique _ _ _ _ _ _ _ a a').2.2⟩

lemma Post.coefficient_bound (b : Post T M R d q t) (w : Bool) (hv : v ∈ verts (T i).J) :
    |coefficient (T i) d w v| ≤ L2 d ^ 12 := by
  cases w
  · simpa [coefficient] using (one_le_pow₀ (n := 12) b.large.regular.one)
  · obtain ⟨hl,hu⟩ := b.weight_bound hv
    exact (abs_of_pos hl).le.trans hu

omit [Fintype V] in
lemma StageSize.total_width (s : StageSize d k q) {E : Type*} {S : E → Finset V} (h : Cells S) (A : Finset E)
      (hs : A.card ≤ n0 d) (g : E → ℝ) (z : ℝ) :
      ((totalTest S A g d z).scope.card : ℝ) ≤ width d := by
    refine le_trans (Nat.cast_le.mpr (test_rows h A g d z)) (le_trans ?_ s.scope_bound.1)
    rw [Nat.cast_mul,Nat.cast_ofNat,mul_comm]
    exact mul_le_mul (by norm_num) (Nat.cast_le.mpr hs) (Nat.cast_nonneg _) (by norm_num)

set_option maxHeartbeats 800000 in
lemma Post.sum_checked [Fintype I] (b : Post T M R d q t) (s : StageSize d k q)
    (X : Finset Y) (ht : L4 d ≤ t) (hq : ∀ i v, ((T i).Q.degree v : ℝ) ≤ 2*t) :
    Checked (sumEvents T R X d t) (tau d) (width d) ((n0 d:ℝ)^3 * togetherCost d) := by
  have hc : |(1:ℝ)| ≤ L2 d ^ 12 := by simpa using one_le_pow₀ (n := 12) b.large.regular.one
  have hh (i : I) : L3 d ^ 100 ≤ (verts (T i).J).card :=
    s.lower_vertices (b.data i).expander
  have he (i : I) (w : Bool) : (if w then (T i).A else (T i).B) ⊆ verts (T i).J := by
    split
    · exact (b.data i).left_sub
    · exact (b.data i).right_sub
  have hn (i : I) (u : Y) : (T i).Q.neighborFinset u ⊆ verts (T i).J :=
    fun v hv ↦ mem_verts.mpr ⟨u,((b.data i).pool ((mem_neighborFinset _ _ _).mp hv)).symm⟩
  have hu {A : Finset Y} {i : I} (ha : A ⊆ verts (T i).J) :
      (A.card : ℝ) ≤ 2 * (verts (T i).J).card :=
    (Nat.cast_le.mpr (card_le_card ha)).trans
      (le_mul_of_one_le_left (Nat.cast_nonneg _) (by norm_num))
  refine Checked.uniform ?_ ?_ (b.sum_col s X) (by unfold togetherCost; positivity) ?_
  · rintro ⟨i,u|c|⟨c,w,u|v⟩⟩ <;> simp only [sumEvents]
    · exact s.tested (b.cell_colors i u)
        (s.lower_rows.trans (Payment.minimum_four s.large s.many))
        (by simp only [card_univ,Fintype.card_fin]; linarith only [s.positive]) (fun _ _ ↦ hc)
    · exact s.tested (b.rows i c) (hh i) (hu inter_subset_right) (fun _ _ ↦ hc)
    · exact s.tested (b.rows i c) (hh i) (hu (he i u))
        (fun _ hv ↦ b.coefficient_bound w (he i u hv))
    · exact s.tested (b.rows i c) (s.lower_rows.trans ht)
        (by rw [card_neighborFinset_eq_degree]; exact hq _ _)
        (fun _ hv ↦ b.coefficient_bound w (hn i v hv))
  · rintro ⟨i,u|c|⟨c,w,u|v⟩⟩ <;> simp only [sumEvents]
    · exact s.total_width (b.cell_colors i u) univ
        (by simpa using s.small.trans s.large.dom) _ _
    · exact s.total_width (b.rows i c) _ ((card_le_card inter_subset_right).trans (b.data i).expander.size) _ _
    · exact s.total_width (b.rows i c) _ ((card_le_card (he i u)).trans (b.data i).expander.size) _ _
    · exact s.total_width (b.rows i c) _ ((card_le_card (hn i v)).trans (b.data i).expander.size) _ _
  · rintro ⟨i,u|c|⟨c,w,u|v⟩⟩ <;> exact le_rfl

end LinearArboricity.Cycles.StageRanks
