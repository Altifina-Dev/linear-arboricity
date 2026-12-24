import LinearArboricity.PaymentSelection

/-! Disjointness and cancellation identities after making all
payments. The incidence tests give numerical loss bounds in both
the free graph and the current pool. -/

open Finset SimpleGraph Real
open scoped Classical

namespace LinearArboricity.Payment
open Body Scale

universe u

variable {V : Type u} [Fintype V] {I : Type*} [Fintype I] {d k : ℕ} {q t ε K ι : ℝ} {M G H : SimpleGraph V} {X Y S : Finset V}
    {T : I → Task V k} {r : ℕ} {v u : V} {j : I} {c : Fin k} {U : Finset (Finset V)} {a : Bool}
    {p : ∀ i, Plan (T i)} {w : Job p} {e : V × V} {x : Job p → V × V}

open Job

theorem choose_payments (h : Inputs T d q t ε K ι X) (ht : Tests T M q t d r U) :
    ∃ (p : ∀ i, Plan (T i)) (x : Job p → V × V), Chosen T d r q t ε K ι X M U p x := by
  let p := fun i => Classical.choice (Task.plan (h.data i).toShape.balance)
  obtain ⟨x, hx, hu, hh⟩ := simultaneous p h ht
  refine ⟨p, x, h, ht, ?_, hu, fun Y hy => hh (Sum.inl ⟨Y,hy⟩),
    fun j c a v => hh (Sum.inr (j,c,a,v))⟩
  intro w
  have hw := (law p h w).support _ (hx w)
  exact ⟨hw.left,hw.right,hw.edge,
    ⟨fun h => hw.fresh.1 (mem_union_left _ h), fun h => hw.fresh.2 (mem_union_left _ h)⟩,hw.tags⟩

namespace Chosen

variable (h : Chosen T d r q t ε K ι X M U p x)
include h

lemma separate {w' : Job p} (hh : v ∈ Transfer.mark M (edge (x w)))
    (he : v ∈ Transfer.mark M (edge (x w'))) : w = w' :=
  card_le_one.mp (h.units v) _ (mem_filter.mpr ⟨mem_univ _,hh⟩)
    _ (mem_filter.mpr ⟨mem_univ _,he⟩)

lemma endpoints {w' : Job p} (hh : endpoint v (x w)) (he : endpoint v (x w')) : w = w' :=
  h.separate (endpoint_mark M hh) (endpoint_mark M he)

lemma loss_bound (j : I) (c : Fin k) (v : V) : loss p x j c v ≤ 1 := by
  refine card_le_one.mpr ?_
  intro w hw z hz
  exact h.endpoints ((p _).lost_endpoint (mem_filter.mp hw).2.2)
    ((p _).lost_endpoint (mem_filter.mp hz).2.2)

lemma valid_loss (he : lost p j c v w (x w)) : 0 < (T j).tag c v := by
  obtain ⟨rfl,he⟩ := he
  rcases he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact (h.valid w).tags.1
  · exact (h.valid w).tags.2

lemma real_loss (j : I) (c : Fin k) (v : V) : loss p x j c v ≤ (T j).tag c v := by
  by_cases hv : loss p x j c v = 0
  · rw [hv]
    exact Nat.zero_le _
  obtain ⟨w, hw⟩ := card_pos.mp (Nat.pos_of_ne_zero hv)
  exact (h.loss_bound _ _ _).trans (h.valid_loss (mem_filter.mp hw).2)

lemma counts (j : I) (c : Fin k) (v : V) :
    tokens p x j c v + loss p x j c v = (T j).tag c v :=
  Nat.sub_add_cancel (h.real_loss j c v)

lemma available (j : I) (c : Fin k) (v : V) : tokens p x j c v ≤ (T j).tag c v ∧
    (T j).tag c v ≤ 2 :=
  ⟨Nat.sub_le _ _, (h.inputs.data j).small _ _⟩

set_option maxHeartbeats 600000 in
lemma neighborhood (j : I) (c : Fin k) (a : Bool) (v : V) :
    (∑ u ∈ ((T j).links a).neighborFinset v, (loss p x j c u : ℝ)) ≤ scale q t a / L4 d := by
  rw [← Nat.cast_sum, loss_sum]
  have hs : 0 ≤ scale q t a := (pow_nonneg h.inputs.large.pos.le 10).trans (h.tests.minimum a)
  have hh := h.neighbors j c a v
  have he : (univ.filter fun w => ∃ u ∈ ((T j).links a).neighborFinset v, lost p j c u w (x w)) =
      univ.filter (fun w => localHit p j c a v w (x w)) := by ext; simp [localHit]
  rw [he]
  exact (Nat.cast_le (α := ℝ) |>.mpr hh).trans (Nat.floor_le (div_nonneg hs h.inputs.large.pos.le))

lemma interval (hY : Y ∈ U) :
    ((Y ∩ blocked M x).card : ℝ) ≤ 4096 * (K * ε) * Transfer.width d := by
  let S := univ.filter fun w => meeting p M Y w (x w)
  have hs : Y ∩ blocked M x ⊆ S.biUnion fun w => Transfer.mark M (edge (x w)) := by
    intro v hv
    obtain ⟨hv, he⟩ := mem_inter.mp hv
    obtain ⟨w, _, he⟩ := mem_biUnion.mp he
    exact mem_biUnion.mpr ⟨w, mem_filter.mpr ⟨mem_univ _,v,hv,he⟩, he⟩
  have hh := (card_le_card hs).trans (card_biUnion_le.trans
    (sum_le_sum (s := S) fun w _ => mark_size h.tests.matching (x w)))
  rw [sum_const, smul_eq_mul] at hh
  have hh' : (S.card : ℝ) ≤ 1024 * (K * ε) * Transfer.width d :=
    (Nat.cast_le.mpr (h.measures _ hY)).trans (Nat.floor_le (by
      have he := h.inputs.positive
      have hk := h.inputs.cost_pos
      positivity))
  have hg := Nat.cast_le (α := ℝ) |>.mpr hh
  rw [Nat.cast_mul, Nat.cast_ofNat] at hg
  linarith only [hh', hg]

omit h [Fintype V] in
lemma loss_count (j : I) (c : Fin k) (Y : Finset V) (f : Fin (p j).count → Prop) [DecidablePred f]
    (hh : ∀ i, (∃ v ∈ Y, lost p j c v ⟨j,i⟩ (x ⟨j,i⟩)) ↔ f i) :
    ∑ v ∈ Y, loss p x j c v = (univ.filter f).card := by
  rw [loss_sum, card_eq_sum_ones, sum_filter, Fintype.sum_sigma, sum_eq_single j]
  · simp only [hh, card_eq_sum_ones, sum_filter]
  · intro l _ hl
    exact sum_eq_zero fun i _ => if_neg (by rintro ⟨v, _, he⟩; exact hl he.1)
  · simp

lemma left (j : I) (c : Fin k) :
    ∑ v ∈ (T j).A, loss p x j c v = (T j).plus c := by
  rw [← (p j).first_count]
  refine loss_count (p := p) (x := x) j c (T j).A (fun i => (p j).first i = c) ?_
  intro i
  have hh := h.valid ⟨j,i⟩
  constructor
  · rintro ⟨v,hv,_,⟨he,_⟩ | ⟨_,he⟩⟩
    · exact he
    · exact (disjoint_left.mp (h.inputs.data j).disjoint (he ▸ hv) hh.right).elim
  · intro hi
    exact ⟨_, hh.left, rfl, Or.inl ⟨hi,rfl⟩⟩

lemma right (j : I) (c : Fin k) :
    ∑ v ∈ (T j).B, loss p x j c v = (T j).minus c := by
  rw [← (p j).second_count]
  refine loss_count (p := p) (x := x) j c (T j).B (fun i => (p j).second i = c) ?_
  intro i
  have hh := h.valid ⟨j,i⟩
  constructor
  · rintro ⟨v,hv,_,⟨_,he⟩ | ⟨he,_⟩⟩
    · exact (disjoint_left.mp (h.inputs.data j).disjoint hh.left (he ▸ hv)).elim
    · exact he
  · intro hi
    exact ⟨_, hh.right, rfl, Or.inr ⟨hi,rfl⟩⟩

theorem equal (j : I) (c : Fin k) :
    ∑ v ∈ (T j).A, tokens p x j c v = ∑ v ∈ (T j).B, tokens p x j c v := by
  have hh (S : Finset V) : (∑ v ∈ S, tokens p x j c v) + (∑ v ∈ S, loss p x j c v) =
      ∑ v ∈ S, (T j).tag c v := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun v _ => h.counts _ _ _
  have hl := hh (T j).A
  have hr := hh (T j).B
  rw [h.left] at hl
  rw [h.right] at hr
  have he := (T j).cancel_balance c
  unfold Task.left Task.right at he
  omega

lemma total (j : I) (c : Fin k) : ∑ v, loss p x j c v = (T j).cost c := by
  have hs : ∑ v, loss p x j c v = ∑ v ∈ (T j).A ∪ (T j).B, loss p x j c v := by
    symm
    refine sum_subset (subset_univ _) ?_
    intro v _ hv
    refine card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr ?_)
    intro w hw
    obtain ⟨he,hh⟩ := (mem_filter.mp hw).2
    subst j
    rcases (p _).lost_endpoint hh with he | he
    · exact hv (mem_union_left _ (he ▸ (h.valid w).left))
    · exact hv (mem_union_right _ (he ▸ (h.valid w).right))
  rw [hs, sum_union (h.inputs.data j).disjoint, h.left, h.right]
  rfl

end Chosen
end LinearArboricity.Payment

/-! Edges moved into the receiver and deleted from each current
pool. Their degrees are exactly the numbers of cancelled tags. -/

open Finset SimpleGraph Real
open scoped Classical

namespace LinearArboricity.Payment
open Body Scale

universe u

variable {V : Type u} [Fintype V] {I : Type*} [Fintype I] {d k : ℕ} {q t ε K ι : ℝ} {M G H : SimpleGraph V} {X Y S : Finset V}
    {T : I → Task V k} {r : ℕ} {v u : V} {j : I} {c : Fin k} {U : Finset (Finset V)} {a : Bool}
    {p : ∀ i, Plan (T i)} {w : Job p} {e : V × V} {x : Job p → V × V}

namespace Job

noncomputable def items (p : ∀ i, Plan (T i)) (j : I) := univ.filter fun w : Job p => w.1 = j

def graph (x : Job p → V × V) (S : Finset (Job p)) :=
  Cycles.joins ⊥ (fun w => edge (x w)) S

noncomputable def paid (p : ∀ i, Plan (T i)) (x : Job p → V × V) (j : I) := graph x (items p j)

noncomputable def unused (p : ∀ i, Plan (T i)) (x : Job p → V × V) (j : I) :=
  (T j).Q \ paid p x j

omit [Fintype V] in
lemma charge_count (x : Job p → V × V) (hn : ∀ w, (x w).1 ≠ (x w).2) (j : I) (v : V) :
    ∑ c, loss p x j c v = ((items p j).filter fun w => endpoint v (x w)).card := by
  simp only [loss, items, card_eq_sum_ones, filter_filter, sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun w _ => ?_
  by_cases hw : w.1 = j
  · by_cases hf : (x w).1 = v
    · have he : (x w).2 ≠ v := fun h => hn w (hf.trans h.symm)
      simp [lost, Plan.lost, endpoint, hw, hf, he]
    · by_cases he : (x w).2 = v
      · simp [lost, Plan.lost, endpoint, hw, hf, he]
      · simp [lost, Plan.lost, endpoint, hw, hf, he]
  · simp [lost, hw]

end Job

open Job

namespace Chosen

variable (h : Chosen T d r q t ε K ι X M U p x) {F : Finset (Job p)}
include h

lemma distinct (w : Job p) : (x w).1 ≠ (x w).2 := (h.valid w).edge.ne

lemma nondiag (w : Job p) : ¬ (edge (x w)).IsDiag := h.distinct w

lemma adjacency : (graph x F).Adj u v ↔ ∃ w ∈ F, edge (x w) = s(u,v) := by
  have hh := Cycles.mem_joins (B := (⊥ : SimpleGraph V)) (S := F) (e := s(u,v)) h.nondiag
  simpa [graph] using hh

lemma incident (he : (graph x F).Adj u v) : ∃ w ∈ F, endpoint u (x w) ∧ edge (x w) = s(u,v) := by
  obtain ⟨w, hw, he⟩ := h.adjacency.mp he
  have hh : u ∈ s((x w).1,(x w).2) := by change u ∈ edge (x w); rw [he]; exact Sym2.mem_mk_left _ _
  exact ⟨w, hw, by simpa [endpoint,eq_comm] using Sym2.mem_iff.mp hh, he⟩

lemma matching (F : Finset (Job p)) (v : V) : (graph x F).degree v ≤ 1 := by
  rw [← card_neighborFinset_eq_degree]
  refine card_le_one.mpr ?_
  intro a ha b hb
  obtain ⟨u, _, hu, he⟩ := h.incident ((mem_neighborFinset _ _ _).mp ha)
  obtain ⟨w, _, hw, he'⟩ := h.incident ((mem_neighborFinset _ _ _).mp hb)
  have heq := h.endpoints hu hw
  subst w
  exact Sym2.congr_right.mp (he.symm.trans he')

lemma charge_degree (F : Finset (Job p)) (v : V) :
    (graph x F).degree v = (F.filter fun w => endpoint v (x w)).card := by
  have hh : (F.filter fun w => endpoint v (x w)).card ≤ 1 :=
    card_le_one.mpr fun _ hu _ hw => h.endpoints (mem_filter.mp hu).2 (mem_filter.mp hw).2
  have he : 0 < (graph x F).degree v ↔ 0 < (F.filter fun w => endpoint v (x w)).card := by
    rw [degree_pos_iff_exists_adj, card_pos]
    constructor
    · rintro ⟨u,hu⟩
      obtain ⟨w,hw,hv,_⟩ := h.incident hu
      exact ⟨w, mem_filter.mpr ⟨hw,hv⟩⟩
    · rintro ⟨w,hw⟩
      obtain ⟨hmem, hv⟩ := mem_filter.mp hw
      rcases hv with rfl | rfl
      · exact ⟨_, h.adjacency.mpr ⟨w,hmem,rfl⟩⟩
      · exact ⟨_, (h.adjacency.mpr ⟨w,hmem,rfl⟩).symm⟩
  have := h.matching F v
  omega

lemma degree (j : I) (v : V) :
    (paid p x j).degree v = ∑ c, loss p x j c v :=
  (h.charge_degree _ _).trans (charge_count x h.distinct j v).symm

lemma single (j : I) (v : V) : ∑ c, loss p x j c v ≤ 1 :=
  (h.degree _ _).symm.le.trans (h.matching _ _)


end Chosen
end LinearArboricity.Payment
