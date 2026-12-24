import LinearArboricity.CutTransferWalk

/-!
The degree sum over one side counts exactly the physical pool
edges used in that color. A joined cycle takes all such edges for
each of its participating expanders, with no repetitions.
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

lemma pool_size (j : b.BodyID) (k : b.Ink i) :
    (r.pool j k).card = ∑ v ∈ (c.T j).A, (leftOver r.P (R j k v)).card := by
  have hh := (Ports.second r.replace j k).sum_degrees_eq_twice_card_edges
  simp_rw [Ports.degree] at hh
  have he : ∑ v ∈ (c.T j).A, (leftOver r.P (R j k v)).card =
      ∑ v ∈ (c.T j).B, (leftOver r.P (R j k v)).card := by
    refine r.stage.equal r.post j k ?_
    simpa only [r.assigned.card] using z.paid.equal j k
  have hu : ∑ v ∈ verts (c.T j).J, (leftOver r.P (R j k v)).card =
      ∑ v, (leftOver r.P (R j k v)).card := by
    refine sum_subset (subset_univ _) ?_
    intro v _ hv
    have hz : R j k v = ∅ :=
      not_nonempty_iff_eq_empty.mp (mt (r.post.support_location j k v) hv)
    simp [leftOver,hz]
  rw [← hu,← (r.post.data j).union,sum_union (r.post.data j).disjoint,← he,← two_mul] at hh
  exact (Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) hh).symm

variable (hs : Sums c.T R z.X b.d (b.time i) r.f) (g : Scale.Growth 60000000 b.d)
include hs g

lemma pool_count (j : b.BodyID) (k : b.Ink i) :
    |((r.pool j k).card:ℝ) - tau b.d*Body.weight b.d j.val| ≤
      tau b.d*Body.weight b.d j.val/L3 b.d^20 := by
  rw [r.pool_size,Nat.cast_sum]
  have hh := r.stage.port_size r.post c.frame.rank_size hs g j k
  rw [c.frame.body] at hh
  exact hh

lemma pool_total (S : Finset b.BodyID) (k : b.Ink i) :
    |((S.biUnion (fun j ↦ r.pool j k)).card:ℝ) -
        tau b.d * ∑ j ∈ S, Body.weight b.d j.val| ≤
      tau b.d * (∑ j ∈ S, Body.weight b.d j.val) / L3 b.d^20 := by
  rw [card_biUnion (fun j _ l _ hn ↦ r.pool_sep k j l hn),Nat.cast_sum,mul_sum,← sum_sub_distrib,
    sum_div]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum (fun j _ ↦ r.pool_count hs g j k))

end Route
end LinearArboricity.Payment
