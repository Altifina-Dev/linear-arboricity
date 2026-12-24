import LinearArboricity.PaymentCaps

/-! Each random choice affects at most four units. For a fixed
choice only the two corresponding neighborhoods on each of the
two graphs, and intervals through the four vertices, matter. -/

open Finset SimpleGraph Real
open scoped Classical

namespace LinearArboricity.Payment
open Body Scale

universe u

variable {V : Type u} [Fintype V] {I : Type*} [Fintype I] {d k : ℕ} {q t ε K ι : ℝ} {M G H : SimpleGraph V} {X Y S : Finset V}
    {T : I → Task V k} {r : ℕ} {v u : V} {j : I} {c : Fin k} {U : Finset (Finset V)} {a : Bool}
    {p : ∀ i, Plan (T i)} {w : Job p} {e : V × V}

namespace Job

omit [Fintype V] [Fintype I] in
lemma local_index {j : I} (hh : lost p j c v w e) :
    w.1 = j ∧ ((p w.1).first w.2 = c ∧ e.1 = v ∨ (p w.1).second w.2 = c ∧ e.2 = v) := hh

variable (p : ∀ i, Plan (T i)) (h : Inputs T d q t ε K ι X) (ht : Tests T M q t d r U)

omit [Fintype I] in
include ht in
lemma interval_count (w : Job p) (e : V × V) :
    (univ.filter fun Y : ↥U => meeting p M Y.val w e).card ≤ 4 * d ^ r := by
  let S := Transfer.mark M (edge e)
  let F v := U.filter fun Y => v ∈ Y
  have hh : (univ.filter fun Y : ↥U => meeting p M Y.val w e).card ≤ (S.biUnion F).card := by
    refine card_le_card_of_injOn Subtype.val ?_ (fun _ _ _ _ hh => Subtype.ext hh)
    intro Y hy
    obtain ⟨v,hv,he⟩ := (mem_filter.mp hy).2
    exact mem_biUnion.mpr ⟨v,he,mem_filter.mpr ⟨Y.property,hv⟩⟩
  refine hh.trans (card_biUnion_le.trans
    ((sum_le_sum (s := S) (fun v _ => ht.overlap v)).trans ?_))
  rw [sum_const, smul_eq_mul]
  exact Nat.mul_le_mul_right _ (mark_size ht.matching _)

include h in
lemma local_count (w : Job p) (e : V × V) :
    (univ.filter fun z : I × Fin k × Bool × V =>
      localHit p z.1 z.2.1 z.2.2.1 z.2.2.2 w e).card ≤ 4 * d := by
  let pick (c : Fin k) (v : V) (a : Bool) :=
    (((T w.1).links a).neighborFinset v).image (fun u => (w.1,c,a,u))
  let F (c : Fin k) (v : V) := univ.biUnion (pick c v)
  have hc (c : Fin k) (v : V) : (F c v).card ≤ 2*d := by
    have hh (a) : (pick c v a).card ≤ d :=
      card_image_le.trans ((h.data _).toShape.link_size a v)
    refine card_biUnion_le.trans ((sum_le_sum (s := univ) (fun a _ => hh a)).trans ?_)
    simp
  let A := F ((p w.1).first w.2) e.1
  let B := F ((p w.1).second w.2) e.2
  have hs : (univ.filter fun z : I × Fin k × Bool × V =>
      localHit p z.1 z.2.1 z.2.2.1 z.2.2.2 w e) ⊆ A ∪ B := by
    rintro ⟨i,c,a,v⟩ hz
    obtain ⟨u,hu,he⟩ := (mem_filter.mp hz).2
    obtain ⟨hi,hh⟩ := local_index he
    change w.1 = i at hi
    subst i
    have had := (mem_neighborFinset _ _ _).mp hu
    change ((p w.1).first w.2 = c ∧ e.1 = u ∨ (p w.1).second w.2 = c ∧ e.2 = u) at hh
    rcases hh with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact mem_union_left _ (mem_biUnion.mpr ⟨a, mem_univ _,
        mem_image.mpr ⟨v, (mem_neighborFinset _ _ _).mpr had.symm, rfl⟩⟩)
    · exact mem_union_right _ (mem_biUnion.mpr ⟨a, mem_univ _,
        mem_image.mpr ⟨v, (mem_neighborFinset _ _ _).mpr had.symm, rfl⟩⟩)
  refine (card_le_card hs).trans ((card_union_le _ _).trans ?_)
  exact le_trans (Nat.add_le_add (hc _ _) (hc _ _)) (by omega)

include h ht in
lemma hit_count (w : Job p) (e : V × V) :
    ((univ.filter fun i : TestID U I k => hit p M i w e).card : ℝ) ≤ overlap d r := by
  have hh : (univ.filter fun i : TestID U I k => hit p M i w e).card =
      (univ.filter fun Y : ↥U => meeting p M Y.val w e).card +
      (univ.filter fun z : I × Fin k × Bool × V =>
        localHit p z.1 z.2.1 z.2.2.1 z.2.2.2 w e).card := by
    simp only [TestID, card_eq_sum_ones, sum_filter, Fintype.sum_sum_type, hit,
      Sum.elim_inl, Sum.elim_inr]
  rw [hh]
  refine (Nat.cast_le.mpr (Nat.add_le_add (interval_count p ht w e) (local_count p h w e))).trans ?_
  push_cast
  have hl := pow_le_pow_right₀ ht.growth.one (show r ≤ r+1 by omega)
  have hu : (d:ℝ) ≤ (d:ℝ) ^ (r+1) := by
    simpa using pow_le_pow_right₀ ht.growth.one (show 1 ≤ r+1 by omega)
  unfold overlap
  linarith only [hl, hu]

include h ht

lemma unit_load (v : V) :
    ∑ w, prob (draw p d X) (unitHit p M v) w ≤ 48 * (K * ε) := by
  let L (u : V) (_ : Job p) (e : V × V) := endpoint u e
  have hh (w : Job p) : prob (draw p d X) (unitHit p M v) w ≤
      ∑ u ∈ Transfer.unit M v, prob (draw p d X) (L u) w := by
    refine prob_union L (law p h w).nonneg ?_
    intro e _ he
    obtain ⟨u, hu, hv⟩ := mem_biUnion.mp he
    have hu' : endpoint u e := by
      simpa [endpoint, eq_comm] using Sym2.mem_iff.mp
        (show u ∈ s(e.1,e.2) from Sym2.mem_toFinset.mp hu)
    refine ⟨u, ?_, hu'⟩
    rcases mem_insert.mp hv with rfl | hv
    · exact mem_insert_self _ _
    · exact mem_insert_of_mem ((mem_neighborFinset _ _ _).mpr
        ((mem_neighborFinset _ _ _).mp hv).symm)
  refine (sum_le_sum (s := univ) (fun w _ => hh w)).trans ?_
  rw [sum_comm]
  refine (sum_le_sum (s := Transfer.unit M v) (fun u _ => endpoints p h u)).trans ?_
  rw [sum_const, nsmul_eq_mul]
  have hc : ((Transfer.unit M v).card : ℝ) ≤ 2 := by
    exact_mod_cast (show (Transfer.unit M v).card ≤ 2 from
      (card_insert_le _ _).trans (Nat.add_le_add_right (ht.matching v) 1))
  linarith only [mul_le_mul_of_nonneg_right hc (mul_nonneg h.cost_pos.le h.positive.le)]

lemma interval_load (Y : ↥U) :
    12 * ∑ w, prob (draw p d X) (meeting p M Y.val) w ≤ (intervalCap d K ε : ℝ) := by
  have hh (w : Job p) : prob (draw p d X) (meeting p M Y.val) w ≤
      ∑ u ∈ Y.val, prob (draw p d X) (unitHit p M u) w :=
    prob_union _ (law p h w).nonneg fun _ _ he => he
  refine le_trans ?_ (interval_cap h ht.growth).2
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  refine (sum_le_sum (s := univ) (fun w _ => hh w)).trans ?_
  rw [sum_comm]
  refine (sum_le_sum (s := Y.val) (fun u _ => unit_load p h ht u)).trans ?_
  rw [sum_const, nsmul_eq_mul, ht.width _ Y.property]

lemma local_load (i : I) (c : Fin k) (a : Bool) (v : V) :
    12 * ∑ w, prob (draw p d X) (localHit p i c a v) w ≤
      (neighborCap d (scale q t a) : ℝ) := by
  let S := ((T i).links a).neighborFinset v
  have hh (w : Job p) : prob (draw p d X) (localHit p i c a v) w ≤
      ∑ u ∈ S, prob (draw p d X) (lost p i c u) w :=
    prob_union _ (law p h w).nonneg fun _ _ he => he
  refine le_trans ?_ (neighbor_cap h.large ht.growth (ht.minimum a)).2
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  refine (sum_le_sum (s := univ) (fun w _ => hh w)).trans ?_
  rw [sum_comm]
  refine (sum_le_sum (s := S) (fun u _ => color p h i c u)).trans ?_
  rw [sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (ht.degree i a v) (by positivity)

lemma simultaneous : ∃ x : Job p → V × V,
    (∀ w, 0 < draw p d X w (x w)) ∧
    (∀ v, (univ.filter fun w => unitHit p M v w (x w)).card ≤ 1) ∧
    ∀ i : TestID U I k, (univ.filter fun w => hit p M i w (x w)).card ≤ cap d q t K ε i := by
  refine mixed (B := overlap d r) (fun w => (law p h w).nonneg) (fun w => (law p h w).total)
    (by have := ht.growth.cover.pos; unfold overlap; positivity)
    ?_ (fun w e _ => hit_count p h ht w e) ?_ ?_ ?_
  · intro w e _
    have hh : (univ.filter fun v => unitHit p M v w e) = Transfer.mark M (edge e) := by
      ext
      simp [unitHit]
    rw [hh]
    exact mark_size ht.matching e
  · rintro (Y | ⟨i,c,a,v⟩)
    · exact (interval_cap h ht.growth).1
    · exact (neighbor_cap h.large ht.growth (ht.minimum a)).1
  · intro v
    exact (unit_load p h ht v).trans (by linarith only [h.small])
  · rintro (Y | ⟨i,c,a,v⟩)
    · exact interval_load p h ht Y
    · exact local_load p h ht i c a v

end Job
end LinearArboricity.Payment

/-! Reading the selected payments as actual cancellations and
blocked vertices. Every payment takes one tag from each of its two
colors, and no vertex loses more than one tag in the stage. -/

open Finset SimpleGraph Real
open scoped Classical

namespace LinearArboricity.Payment
open Body Scale

universe u

variable {V : Type u} [Fintype V] {I : Type*} [Fintype I] {d k : ℕ} {q t ε K ι : ℝ} {M G H : SimpleGraph V} {X Y S : Finset V}
    {T : I → Task V k} {r : ℕ} {v u : V} {j : I} {c : Fin k} {U : Finset (Finset V)} {a : Bool}
    {p : ∀ i, Plan (T i)} {w : Job p} {e : V × V} {x : Job p → V × V}

namespace Job

noncomputable def loss (p : ∀ i, Plan (T i)) (x : Job p → V × V) (j : I) (c : Fin k)
    (v : V) := (univ.filter fun w => lost p j c v w (x w)).card

noncomputable def tokens (p : ∀ i, Plan (T i)) (x : Job p → V × V)
    (j : I) (c : Fin k) (v : V) := (T j).tag c v - loss p x j c v

noncomputable def blocked (M : SimpleGraph V) (x : Job p → V × V) :=
  univ.biUnion fun w => Transfer.mark M (edge (x w))

omit [Fintype V] [Fintype I] in
lemma location {u v : V} (hu : lost p j c u w e) (hv : lost p j c v w e) : u = v := by
  rcases hu.2 with ⟨hl,hh⟩ | ⟨hl,hh⟩ <;> rcases hv.2 with ⟨hr,he⟩ | ⟨hr,he⟩
  · exact hh.symm.trans he
  · exact ((p w.1).different w.2 (hl.trans hr.symm)).elim
  · exact ((p w.1).different w.2 (hr.trans hl.symm)).elim
  · exact hh.symm.trans he

omit [Fintype V] in
lemma loss_sum (Y : Finset V) :
    ∑ v ∈ Y, loss p x j c v =
      (univ.filter fun w => ∃ v ∈ Y, lost p j c v w (x w)).card := by
  have hh (w : Job p) : ∑ v ∈ Y, (if lost p j c v w (x w) then (1:ℕ) else 0) =
      if ∃ v ∈ Y, lost p j c v w (x w) then 1 else 0 := by
    split
    next he =>
      obtain ⟨u, hu, he⟩ := he
      rw [sum_eq_single_of_mem u hu, if_pos he]
      exact fun v _ hn => if_neg (fun hv => hn (location hv he))
    next hn =>
      exact sum_eq_zero fun v hv => if_neg (fun he => hn ⟨v,hv,he⟩)
  simp only [loss, card_eq_sum_ones, sum_filter]
  rw [sum_comm]
  exact sum_congr rfl fun w _ => hh w

omit [Fintype I] in
lemma endpoint_mark (M : SimpleGraph V) (hv : endpoint v e) : v ∈ Transfer.mark M (edge e) :=
  mem_biUnion.mpr ⟨v, Sym2.mem_toFinset.mpr (Sym2.mem_iff.mpr (by simpa [eq_comm,endpoint] using hv)),
    mem_insert_self _ _⟩

end Job

structure Chosen (T : I → Task V k) (d r : ℕ) (q t ε K ι : ℝ) (X : Finset V)
    (M : SimpleGraph V) (U : Finset (Finset V)) (p : ∀ i, Plan (T i))
    (x : Job p → V × V) : Prop where
  inputs : Inputs T d q t ε K ι X
  tests : Tests T M q t d r U
  valid : ∀ w, (T w.1).Valid X ((p w.1).first w.2) ((p w.1).second w.2) (x w)
  units : ∀ v, (univ.filter fun w => Job.unitHit p M v w (x w)).card ≤ 1
  measures : ∀ Y ∈ U, (univ.filter fun w => Job.meeting p M Y w (x w)).card ≤ intervalCap d K ε
  neighbors : ∀ j c a v,
    (univ.filter fun w => Job.localHit p j c a v w (x w)).card ≤ neighborCap d (scale q t a)


end LinearArboricity.Payment
