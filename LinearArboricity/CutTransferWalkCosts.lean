import LinearArboricity.CutTransferWalkPool

/-!
Blocked edges of the physical pool matching, and the total incidence
bound at a vertex. The multiplicity at a vertex in a fixed color and
expander is the number of unpaired ends immediately after the first
joins.
-/

open Finset SimpleGraph Real
open scoped Classical

namespace LinearArboricity.Payment
open Body Scale Waiting Splitting

universe u

variable {V : Type u} [Fintype V]
variable {b : Setup V} {i : b.Time} {s : Position b i.val}
    {A W : Finset (Finset V)} {v u : V}
    {c : ColorsAt b i s A}
    {z : Moves c W} {R : Moves.Places c}
open Cycles Cycles.StageRanks Cut Cut.Draw Cut.Join

attribute [local instance 2500] Nibble.pointDec

namespace Route

variable (r : Route z R) {k : b.Ink i} {w : (r.after k).Walk v v}

lemma at_vertex (j : b.BodyID) (k : b.Ink i) (v : V) :
    ((r.pool j k).filter fun e ↦ v ∈ e).card = (leftOver r.P (R j k v)).card := by
  rw [pool,← incidenceFinset_eq_filter,card_incidenceFinset_eq_degree,Ports.degree]

lemma pool_at_most (j : b.BodyID) (k : b.Ink i) (v : V) :
    ((r.pool j k).filter fun e ↦ v ∈ e).card ≤ 2 := by
  rw [r.at_vertex]
  exact (card_filter_le _ _).trans (r.post.bound _ _ _)

include r in
lemma token_load (v : V) : ∑ j, ∑ k, (R j k v).card ≤ 2*(b.ks.get i) := by
  rw [sum_comm]
  have h (k : b.Ink i) : ∑ j, (R j k v).card ≤ 2 := by
    simp_rw [r.assigned.card]
    exact (sum_le_sum (fun j _ ↦ (z.paid.available j k v).1)).trans
      ((Nat.le_add_left _ _).trans (c.split.capacity k v))
  exact (sum_le_sum (fun k _ ↦ h k)).trans (by simp [Setup.Ink,mul_comm])

variable (hs : Sums c.T R z.X b.d (b.time i) r.f)
include hs

lemma pool_load (v : V) :
    ∑ j, ∑ k, (((r.pool j k).filter fun e ↦ v ∈ e).card:ℝ) ≤
      (1+1/log b.d)*2*tau b.d*(b.ks.get i) := by
  simp_rw [r.at_vertex]
  exact r.stage.load_bound r.post c.frame.rank_size hs z.paid.inputs.overlap v (r.token_load v)

lemma pool_blocked (g : Scale.Growth 60000000 b.d) (j : b.BodyID) (k : b.Ink i) :
    (((r.pool j k).filter fun e ↦ ∃ v ∈ z.X, v ∈ e).card:ℝ) ≤
      5*iota b.w*tau b.d*Body.weight b.d j.val := by
  have hp := b.large.growth.log_degree
  have hh : log b.d ≤ L3 b.d :=
    b.large.log.trans ((le_self_pow₀ b.large.regular.one
      (by decide : 5000 ≠ 0)).trans b.large.sizes.two_le)
  have hi : 1/L3 b.d^20 ≤ iota b.w := by
    have hc := (b.scales.base 0)
    refine le_trans (one_div_le_one_div_of_le hc.positive_log
      (hh.trans (le_self_pow₀ (hp.le.trans hh) (by decide : 20 ≠ 0)))) ?_
    exact (hc.bound (Real.one_le_rpow hp.le (by norm_num))).trans hc.weak
  have ht : ∑ v ∈ z.X, ((R j k v).card:ℝ) ≤ 3*iota b.w*Body.weight b.d (c.T j).J := by
    simp_rw [r.assigned.card]
    exact (sum_le_sum (fun v _ ↦ Nat.cast_le.mpr (z.paid.available j k v).1)).trans
      (z.paid.after j k)
  have hu := r.stage.blocked r.post c.frame.rank_size hs g j k hi ht
  rw [c.frame.body] at hu
  let A (v) := (r.pool j k).filter fun e ↦ v ∈ e
  have he : ((r.pool j k).filter fun e ↦ ∃ v ∈ z.X, v ∈ e) ⊆ z.X.biUnion A := by
    intro e he
    obtain ⟨he,v,hv,hv'⟩ := mem_filter.mp he
    exact mem_biUnion.mpr ⟨v,hv,mem_filter.mpr ⟨he,hv'⟩⟩
  refine le_trans (Nat.cast_le.mpr ((card_le_card he).trans card_biUnion_le)) ?_
  simpa only [A,Nat.cast_sum,r.at_vertex] using hu

end Route
end LinearArboricity.Payment
