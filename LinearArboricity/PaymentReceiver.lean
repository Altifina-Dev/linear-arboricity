import LinearArboricity.PaymentLoss

/-! The actual graphs after a payment round. Paid edges are
removed only from their own pool and appended to the receiver. -/

open Finset SimpleGraph Real
open scoped Classical

namespace LinearArboricity.Payment
open Body Scale

universe u

variable {V : Type u} [Fintype V] {I : Type*} [Fintype I] {d k : ℕ} {q t ε K ι : ℝ} {M G H : SimpleGraph V} {X Y S : Finset V}
    {T : I → Task V k} {r : ℕ} {v u : V} {j : I} {c : Fin k} {U : Finset (Finset V)} {a : Bool}
    {p : ∀ i, Plan (T i)} {w : Job p} {e : V × V} {x : Job p → V × V}

open Job Cycles

namespace Chosen

variable (h : Chosen T d r q t ε K ι X M U p x)
include h

lemma in_pool (j : I) : paid p x j ≤ (T j).Q := by
  intro u v he
  obtain ⟨w, hw, hEq⟩ := h.adjacency.mp he
  have hh : w.1 = j := (mem_filter.mp hw).2
  subst j
  have hs : edge (x w) ∈ (T w.1).Q.edgeSet := (h.valid w).edge
  rw [hEq] at hs
  exact hs

lemma deleted (j : I) (v : V) :
    (((T j).Q.neighborFinset v) \ (unused p x j).neighborFinset v).card ≤ 1 := by
  refine le_trans (card_le_card ?_) (h.matching (items p j) v)
  intro u hu
  obtain ⟨hu, hn⟩ := mem_sdiff.mp hu
  exact (mem_neighborFinset _ _ _).mpr (of_not_not fun he =>
    hn ((mem_neighborFinset _ _ _).mpr ⟨(mem_neighborFinset _ _ _).mp hu, he⟩))

lemma pool_neighbors (j : I) (c : Fin k) (v : V) :
    (∑ u ∈ (T j).Q.neighborFinset v,
      (((T j).tag c u : ℝ) - tokens p x j c u)) ≤ t / L4 d := by
  refine le_trans ?_ (h.neighborhood j c true v)
  refine le_of_eq (sum_congr rfl fun u _ => ?_)
  rw [← h.counts, Nat.cast_add, add_sub_cancel_left]

lemma pool_degrees (j : I) (v : V) :
    (unused p x j).degree v + ∑ c, loss p x j c v = (T j).Q.degree v := by
  rw [← h.degree]
  exact Waiting.removed (h.in_pool j) v

lemma row_balance (j : I) (v : V) :
    (∑ c, tokens p x j c v) + (paid p x j).degree v = ∑ c, (T j).tag c v := by
  rw [h.degree, ← sum_add_distrib]
  exact sum_congr rfl fun c _ => h.counts _ _ _

lemma all_paid : Waiting.joined (paid p x) univ = graph x univ := by
  ext u v
  constructor
  · rintro ⟨j,_,hh⟩
    obtain ⟨w,_,he⟩ := h.adjacency.mp hh
    exact h.adjacency.mpr ⟨w,mem_univ _,he⟩
  · intro hh
    obtain ⟨w,_,he⟩ := h.adjacency.mp hh
    exact ⟨w.1, mem_univ _, h.adjacency.mpr ⟨w,mem_filter.mpr ⟨mem_univ _,rfl⟩,he⟩⟩

lemma apart : Waiting.Apart (paid p x) univ := by
  intro i _ j _ u v ha hb
  obtain ⟨w, hw, he, _⟩ := h.incident ha
  obtain ⟨w', hw', he', _⟩ := h.incident hb
  have heq := h.endpoints he he'
  subst w'
  exact (show w.1 = i from (mem_filter.mp hw).2).symm.trans (mem_filter.mp hw').2

lemma only_one (v : V) : ∑ j, ∑ c, loss p x j c v ≤ 1 := by
  simp_rw [← h.degree]
  rw [← h.apart.degree, h.all_paid]
  exact h.matching _ v

end Chosen

namespace Job

noncomputable def enlarged (H M : SimpleGraph V) (x : Job p → V × V) :=
  keep M (· ∈ blocked M x) ⊔ Cycles.joins H (fun w => edge (x w)) univ

noncomputable def spare (M : SimpleGraph V) (x : Job p → V × V) :=
  keep M (· ∉ blocked M x)

end Job

structure Ready (T : I → Task V k) (G H M : SimpleGraph V) (X : Finset V) : Prop where
  receiver : Transfer.Receiver G H M X
  sub : ∀ i, (T i).Q ≤ G
  unused : ∀ i u v, (T i).Q.Adj u v → ¬M.Adj u v

namespace Chosen

variable (h : Chosen T d r q t ε K ι X M U p x) (g : Ready T G H M X)
include h

lemma closed (ha : M.Adj v u) (hv : v ∈ blocked M x) : u ∈ blocked M x := by
  obtain ⟨w, hw, hv⟩ := mem_biUnion.mp hv
  obtain ⟨y, hy, hv⟩ := mem_biUnion.mp hv
  refine mem_biUnion.mpr ⟨w, hw, mem_biUnion.mpr ⟨y, hy, ?_⟩⟩
  rcases mem_insert.mp hv with rfl | hv
  · exact mem_insert_of_mem ((mem_neighborFinset _ _ _).mpr ha)
  · have hb := ((mem_neighborFinset _ _ _).mp hv).symm
    have hu : u = y := card_le_one.mp (h.tests.matching v)
      _ ((mem_neighborFinset _ _ _).mpr ha) _ ((mem_neighborFinset _ _ _).mpr hb)
    subst u
    exact mem_insert_self _ _

lemma expand (H : SimpleGraph V) :
    enlarged H M x ⊔ spare M x = M ⊔ Cycles.joins H (fun w => edge (x w)) univ := by
  ext u v
  constructor
  · rintro ((hh | hh) | hh)
    · exact .inl hh.1
    · exact .inr hh
    · exact .inl hh.1
  · rintro (hh | hh)
    · by_cases hu : u ∈ blocked M x
      · exact .inl (.inl ⟨hh,hu,h.closed hh hu⟩)
      · exact .inr ⟨hh,hu,fun hv => hu (h.closed hh.symm hv)⟩
    · exact .inl (.inr hh)

lemma formula (H : SimpleGraph V) :
    enlarged H M x ⊔ spare M x = H ⊔ M ⊔ Waiting.joined (paid p x) univ := by
  rw [h.expand, h.all_paid]
  unfold graph Cycles.joins
  rw [bot_sup_eq]
  ac_rfl

include g

lemma active (hv : v ∈ edge (x w)) : v ∈ M.support := by
  apply (g.receiver.clear _).mpr
  rcases Sym2.mem_iff.mp (show v ∈ s((x w).1,(x w).2) from hv) with rfl | rfl
  · exact (h.valid w).fresh.1
  · exact (h.valid w).fresh.2

lemma linear : IsLinearForest (M ⊔ Cycles.joins H (fun w => edge (x w)) univ) := by
  refine Cycles.joins_forest g.receiver.matching (sup_comm H M ▸ g.receiver.linear)
    _ h.nondiag (fun w => g.unused _ _ _ (h.valid w).edge) ?_ ?_ _
  · intro w u hu v hv y hy
    refine Set.disjoint_left.mp g.receiver.separate ⟨y,hy⟩ ?_
    rcases hv with rfl | hv
    · exact h.active g hu
    · exact ⟨u,hv.symm⟩
  · intro w w' hn hh
    obtain ⟨u,hu,v,hv,he⟩ := hh
    refine hn (h.separate (v := v) ?_ ?_)
    · refine mem_biUnion.mpr ⟨u, Sym2.mem_toFinset.mpr hu, ?_⟩
      rcases he with rfl | he
      · exact mem_insert_self _ _
      · exact mem_insert_of_mem ((mem_neighborFinset _ _ _).mpr he)
    · exact mem_biUnion.mpr ⟨v, Sym2.mem_toFinset.mpr hv, mem_insert_self _ _⟩

theorem receive : Transfer.Receiver G (enlarged H M x) (spare M x) (X ∪ blocked M x) := by
  have he := h.expand H
  have hl : H ⊔ M ≤ enlarged H M x ⊔ spare M x := by rw [h.formula]; exact le_sup_left
  refine ⟨?_, he.symm ▸ h.linear g, fun v => (g.receiver.spanning v).trans (degree_le_of_le hl), ?_,
    fun v => le_trans (degree_le_of_le (keep_le M (· ∉ blocked M x))) (g.receiver.matching v), ?_⟩
  · rw [h.formula]
    exact sup_le g.receiver.sub (Waiting.joined_le fun j _ => (h.in_pool j).trans (g.sub j))
  · refine Set.disjoint_left.mpr ?_
    rintro u ⟨v,hu⟩ ⟨z,hz⟩
    rcases hu with hu | hu
    · exact hz.2.1 hu.2.1
    rcases (Cycles.mem_joins (e := s(u,v)) (B := H) (S := univ) h.nondiag).mp hu with
      hu | ⟨w, hw, he⟩
    · exact Set.disjoint_left.mp g.receiver.separate ⟨v,hu⟩ ⟨z,hz.1⟩
    · have hh : u ∈ edge (x w) := by rw [he]; exact Sym2.mem_mk_left _ _
      exact hz.2.1 (mem_biUnion.mpr ⟨w,hw,
        mem_biUnion.mpr ⟨u,Sym2.mem_toFinset.mpr hh,mem_insert_self _ _⟩⟩)
  · intro u
    rw [mem_union, not_or]
    constructor
    · rintro ⟨v,hv⟩
      exact ⟨(g.receiver.clear u).mp ⟨v,hv.1⟩,hv.2.1⟩
    · rintro ⟨hu,hn⟩
      obtain ⟨v,hv⟩ := (g.receiver.clear u).mpr hu
      exact ⟨v,hv,hn,fun hv' => hn (h.closed hv.symm hv')⟩

end Chosen
end LinearArboricity.Payment

/-! The scalar estimates after payment in §10.4. Losses on either
side are bounded by the total price of the color. -/

open Finset SimpleGraph Real
open scoped Classical

namespace LinearArboricity.Payment
open Body Scale

universe u

variable {V : Type u} [Fintype V] {I : Type*} [Fintype I] {d k : ℕ} {q t ε K ι : ℝ} {M G H : SimpleGraph V} {X Y S : Finset V}
    {T : I → Task V k} {r : ℕ} {v u : V} {j : I} {c : Fin k} {U : Finset (Finset V)} {a : Bool}
    {p : ∀ i, Plan (T i)} {w : Job p} {e : V × V} {x : Job p → V × V}

lemma scalar_slack (hd : Pool.Large d) :
    L4 d ^ (-(3:ℝ)/4) + L2 d ^ 12 / L4 d ≤ L4 d ^ (-(2:ℝ)/3) := by
  have hp := hd.pos
  have he : 2 ≤ L4 d ^ ((1:ℝ)/12) := by
    have hh := Real.rpow_le_rpow (by norm_num : (0:ℝ) ≤ 2^12)
      (show (2:ℝ)^12 ≤ L4 d by norm_num; exact small_constant hd) (by norm_num : 0 ≤ (1:ℝ)/12)
    rw [← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2),
      show ((12:ℕ):ℝ) * (1/12) = 1 by norm_num, Real.rpow_one] at hh
    exact hh
  have hs : L2 d ^ 12 ≤ L4 d ^ ((1:ℝ)/4) :=
    (pow_le_pow_right₀ hd.regular.one (by decide : 12 ≤ 15)).trans (fourth_root hd)
  apply le_of_mul_le_mul_right _ hp
  rw [add_mul, div_mul_cancel₀ _ hp.ne', ← Real.rpow_add_one hp.ne', ← Real.rpow_add_one hp.ne',
    show -(3:ℝ)/4 + 1 = 1/4 by norm_num,
    show -(2:ℝ)/3 + 1 = 1/12 + 1/4 by norm_num, Real.rpow_add hp]
  linarith only [hs,mul_le_mul_of_nonneg_right he (Real.rpow_nonneg hp.le ((1:ℝ)/4))]

namespace Chosen
open Job

variable (h : Chosen T d r q t ε K ι X M U p x) {s : ℝ} {g : V → ℝ}
include h

lemma region_sub (hy : (T j).Region q t Y s) : Y ⊆ verts (T j).J := by
  have hh := (h.inputs.data j).toShape
  rcases hy with ⟨(rfl | rfl),_⟩ | ⟨v,_,(⟨rfl,_⟩ | ⟨rfl,_⟩)⟩
  · exact hh.left_sub
  · exact hh.right_sub
  · exact fun u hu => mem_verts.mpr ⟨v,(hh.pool ((mem_neighborFinset _ _ _).mp hu)).symm⟩
  · exact fun u hu => mem_verts.mpr ⟨v,(hh.free ((mem_neighborFinset _ _ _).mp hu)).symm⟩

lemma region_loss (hy : (T j).Region q t Y s) (c : Fin k) :
    ∑ v ∈ Y, (loss p x j c v : ℝ) ≤ s / L4 d := by
  rcases hy with ⟨_,rfl⟩ | ⟨v,_,(⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)⟩
  · have hh := h.inputs.data j
    have hd := h.inputs.large
    have hp := hd.pos
    have hw := hh.toShape.weight_pos hd
    refine le_trans (sum_le_sum_of_subset_of_nonneg (subset_univ Y)
      (fun v _ _ => Nat.cast_nonneg _)) ?_
    rw [← Nat.cast_sum, h.total]
    have he := (div_le_div_iff₀ hw (pow_pos hp _)).mp (hh.color_price hd c)
    have hc : (1:ℝ) ≤ 12 * L4 d := by linarith only [hd.one]
    rw [le_div_iff₀ hp]
    linarith only [he, hh.toShape.weight_upper hd,
      mul_le_mul_of_nonneg_left hc (mul_nonneg (Nat.cast_nonneg (α := ℝ) ((T j).cost c)) hp.le)]
  · exact h.neighborhood _ _ true v
  · exact h.neighborhood _ _ false v

lemma coefficient (hg : (T j).Coefficient d g) (hv : v ∈ verts (T j).J) :
    |g v| ≤ L2 d ^ 12 := by
  have hd := h.inputs.large
  have hh := (h.inputs.data j).toShape
  rcases hg with rfl | rfl
  · simpa using one_le_pow₀ (n := 12) hd.regular.one
  · have hp := hh.share_pos hd hv
    rw [abs_of_pos (one_div_pos.mpr hp), div_le_iff₀ hp, mul_comm]
    exact (div_le_iff₀ (pow_pos hd.regular.pos _)).mp (hh.expander.share_le hd.regular hv)

theorem token_scalar (hy : (T j).Region q t Y s) (hg : (T j).Coefficient d g) (c : Fin k) :
    |∑ v ∈ Y, g v * ((tokens p x j c v : ℝ) / 2 - share d (T j).J v)| ≤
      L4 d ^ (-(2:ℝ)/3) * s := by
  have hd := h.inputs.large
  have hl := h.region_loss hy c
  have hs : 0 ≤ s := by
    have hh := (le_div_iff₀ hd.pos).mp hl
    exact (mul_nonneg (sum_nonneg fun _ _ => Nat.cast_nonneg _) hd.pos.le).trans hh
  have hb (v) : (tokens p x j c v : ℝ) / 2 - share d (T j).J v =
      (T j).center d c v - (loss p x j c v : ℝ) / 2 := by
    unfold Task.center
    rw [← h.counts, Nat.cast_add]
    ring
  have hh (v) (hv : v ∈ Y) : |g v * ((loss p x j c v : ℝ) / 2)| ≤
      L2 d ^ 12 * loss p x j c v := by
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (loss p x j c v : ℝ)/2)]
    exact mul_le_mul (h.coefficient hg (h.region_sub hy hv))
      (half_le_self (Nat.cast_nonneg _)) (by positivity) (pow_nonneg hd.regular.pos.le _)
  simp_rw [hb, mul_sub]
  rw [sum_sub_distrib]
  refine (abs_sub _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_right (scalar_slack hd) hs))
  rw [add_mul]
  refine add_le_add ((h.inputs.data j).scalar _ _ _ hy _ hg) ?_
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum hh).trans ?_)
  rw [← mul_sum, div_mul_eq_mul_div, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left hl (pow_nonneg hd.regular.pos.le _)

end Chosen
end LinearArboricity.Payment
