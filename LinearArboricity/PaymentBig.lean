import LinearArboricity.PaymentBanks

/-! Large-family cycles use all participating pool edges. Combining
the losses before and after each watch gives the fraction in §12. -/

open Finset SimpleGraph Real
open scoped Classical

namespace LinearArboricity.Payment
open Body Scale Waiting Splitting

universe u

variable {V : Type u} [Fintype V]
variable {b : Setup V} {i : b.Time} {s : Position b i.val}
    {A W : Finset (Finset V)} {v u : V}
    {c : ColorsAt b i s A}
    {z : Moves c c.saved} {R : Moves.Places c}
open Cycles Cycles.StageRanks Cut Cut.Draw Cut.Join


open Terminal.Sequence

namespace Route

variable (r : Route z R) {Y : Finset V} {k : b.Ink i}
    {w : (r.after k).Walk v v} (hw : w.IsCycle)
    (hp : ∃ x : Port r.P R k, (r.after k).Reachable v (siteOf r.P R k x))
    (h : Picked r) (hy : Loss z.X Y r.watched (iota b.w))

variable (ht : b.θ ≤ 1) (hi : iota b.w ≤ b.θ/1000) (g : Scale.Growth 60000000 b.d)
include h hy hi g

lemma pool_safe (j : b.BodyID) (k : b.Ink i) :
    (1-b.θ/50)*(r.pool j k).card ≤ ((survives (r.pool j k) Y).card:ℝ) := by
  let S := r.pool j k
  have hh : S ⊆ survives S z.X ∪ S.filter fun e => ∃ v ∈ z.X, v ∈ e := by
    intro e he
    by_cases hm : ∀ v ∈ e, v ∉ z.X
    · exact mem_union_left _ (mem_survives.mpr ⟨he,hm⟩)
    push_neg at hm
    obtain ⟨v,hv,hx⟩ := hm
    exact mem_union_right _ (mem_filter.mpr ⟨he,v,hx,hv⟩)
  have hc := (Nat.cast_le (α := ℝ)).mpr ((card_le_card hh).trans (card_union_le _ _))
  rw [Nat.cast_add] at hc
  have hf : pathEnds S ∈ r.watched := mem_union_right _ (mem_biUnion.mpr
    ⟨j,mem_univ _,mem_image.mpr ⟨k,mem_univ _,rfl⟩⟩)
  have hd := Clean.drift (r.completed k).two (r.piece_sub j k) (hy _ hf) b.scales.iota_pos.le
  have he := mul_le_mul_of_nonneg_left (r.pool_worth h g j k) b.scales.iota_pos.le
  have hl := mul_le_mul_of_nonneg_right hi (Nat.cast_nonneg (α := ℝ) S.card)
  unfold S at *
  linarith only [hc,hd,he,r.pool_blocked h.sums g j k,hl,
    mul_nonneg b.scales.iota_pos.le (Nat.cast_nonneg (α := ℝ) (r.pool j k).card)]

include hw hp ht

lemma big_offer (ha : ¬small b (r.labels k v)) :
    ∃ E, Offer b Y r.bank r.tickets w.edges.toFinset E .large := by
  let U := r.labels k v
  let E j := r.pool j k
  have hd : (U : Set b.BodyID).PairwiseDisjoint E :=
    fun j _ l _ hn => r.pool_sep k j l hn
  refine ⟨U.biUnion E,fun e he => ?_,by decide,fun _ => ⟨fun e he => ?_,?_,?_⟩,
    by simp,by simp,by simp⟩
  · obtain ⟨j,hj,h⟩ := mem_biUnion.mp he
    exact List.mem_toFinset.mpr (r.pool_on hw hp hj _ h)
  · obtain ⟨j,_,h⟩ := mem_biUnion.mp he
    exact mem_biUnion.mpr ⟨j,mem_univ _,mem_biUnion.mpr ⟨k,mem_univ _,h⟩⟩
  · have hh : (1+b.θ/2)*b.d ≤ ∑ j ∈ U, Body.weight b.d j.val := le_of_not_ge ha
    have hu := mul_le_mul_of_nonneg_left hh (mul_nonneg
      (by linarith only [ht] : 0 ≤ 1-b.θ/50) b.large.tau.1)
    rw [card_biUnion hd,Nat.cast_sum]
    refine le_trans (by linarith only [hu] :
        (1-b.θ/50)*tau b.d*(1+b.θ/2)*b.d ≤
          (1-b.θ/50)*tau b.d * ∑ j ∈ U, Body.weight b.d j.val) ?_
    rw [mul_sum]
    refine sum_le_sum fun j _ => ?_
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_right
      (by linarith only [hi,b.scales.iota_pos] : 1-b.θ/50 ≤ 1-iota b.w)
      (mul_nonneg b.large.tau.1 (small.pos j))).trans (r.relative_count h g j k)
  · rw [Clean.card_union U E hd,card_biUnion hd,Nat.cast_sum,Nat.cast_sum,mul_sum]
    exact sum_le_sum fun j _ => r.pool_safe h hy hi g j k

end Route
end LinearArboricity.Payment
