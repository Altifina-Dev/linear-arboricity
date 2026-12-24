import LinearArboricity.FullWatchGraphs
import LinearArboricity.FullProtectFloor
import LinearArboricity.PaymentBoardBranch
import LinearArboricity.PaymentRemainder
import LinearArboricity.WaitingTagMeasures

/-! Side densities for every coarse group, including the final remainder.
The two tests of an expander use the same bipartition at every stage.
Each allowance is exactly the total mass on the chosen side. -/

open Finset SimpleGraph Real
open scoped Classical

namespace LinearArboricity.Payment.Setup
open Body Scale Waiting Splitting

universe u

variable {V : Type u} [Fintype V] (b : Setup V)

structure Walls (b : Setup V) where
  left : b.BodyID → Finset V
  right : b.BodyID → Finset V
  apart : ∀ j, Disjoint (left j) (right j)
  covers : ∀ j, left j ∪ right j = verts j.val
  sides : ∀ j, Sides j.val (left j)

noncomputable def walls : b.Walls := by
  choose X Y h using fun j => (b.expander j).parts
  exact ⟨X,Y,fun j => (h j).1,fun j => (h j).2.1,fun j => (h j).2.2.1⟩

abbrev BatchID := b.BodyID × Label b.ks

noncomputable def waitingCount (a : b.BatchID) (v : V) :=
  (group a.1.val b.R b.E a.2).degree v

lemma waiting_balanced (a : b.BatchID) :
    Balanced a.1.val b.d (cost b.ks b.n a.2) (b.waitingCount a) := by
  obtain ⟨j,_|i⟩ := a
  · exact (b.ready.tagged _ j.property).rest
  · exact (b.ready.tagged _ j.property).stages i

lemma waiting_cap (a : b.BatchID) (v : V) :
    b.waitingCount a v ≤ 2 * cost b.ks b.n a.2 := by
  obtain ⟨j,_|i⟩ := a
  · obtain ⟨ho,hq⟩ := final_quota b.ready.history
    exact Coarse.portion_degree ho hq j.val v
  · obtain ⟨_,_,_,h⟩ := Channel.First.branch b i
    exact Coarse.portion_degree h.directed h.quota j.val v

lemma waiting_total (v : V) : ∑ a, b.waitingCount a v ≤ b.d := by
  rw [Fintype.sum_prod_type]
  refine le_trans (sum_le_sum ?_) (b.body_degrees v)
  intro j _
  rw [Fintype.sum_option]
  exact ((b.ready.tagged _ j.property).cover v).ge

noncomputable def waitingSide (Y : b.BodyID → Finset V) (a : b.BatchID) :=
  Waiting.tags (cost b.ks b.n a.2) (b.waitingCount a) (Y a.1)

noncomputable def sideTotal (Y : b.BodyID → Finset V) (a : b.BatchID) :=
  ∑ v, b.waitingSide Y a v

lemma sideTotal_eq (Y : b.BodyID → Finset V) (a : b.BatchID) :
    b.sideTotal Y a =
      ∑ v ∈ Y a.1, (b.waitingCount a v : ℝ) / (2 * cost b.ks b.n a.2) := by
  unfold sideTotal waitingSide Waiting.tags
  rw [← sum_filter]
  simp

lemma waiting_side (w : b.Walls) (Y : b.BodyID → Finset V)
    (hy : ∀ j, Y j = w.left j ∨ Y j = w.right j) :
    Protect.Measures (b.waitingSide Y) (b.sideTotal Y) 1 b.d := by
  have hh := tag_measures b.large (fun a : b.BatchID => a.1.val) b.waitingCount
    (fun a => cost b.ks b.n a.2) (fun a => Y a.1) (fun a => b.expander a.1)
    b.waiting_cap (fun a => (b.waiting_balanced a).tag_bound b.large (b.expander a.1)
      (minimum_cost b.schedule a.2) (fun _ => degree_le_of_le (portion_sub _ _)) _)
    (K := 1) (fun v => by rw [pow_one]; exact b.waiting_total v)
  refine ⟨hh.range, fun _ => le_rfl, ?_, hh.overlap⟩
  intro a
  have hf := (b.waiting_balanced a).side_floor b.large (b.expander a.1)
    (minimum_cost b.schedule a.2) (w.sides a.1) (w.covers a.1) (w.apart a.1)
  have he : log b.d ^ 12 ≤ weight b.d a.1.val / 4 := by
    linarith only [weight_eighth b.large (b.expander a.1),
      pow_nonneg (zero_le_one.trans b.large.growth.log_degree.le) 12]
  rw [sideTotal_eq]
  rcases hy a.1 with h|h
  · rw [h]; exact he.trans hf.1
  · rw [h]; exact he.trans hf.2

noncomputable def bothSides (w : b.Walls) :=
  Sum.elim (b.waitingSide w.left) (b.waitingSide w.right)

noncomputable def bothTotals (w : b.Walls) :=
  Sum.elim (b.sideTotal w.left) (b.sideTotal w.right)

theorem waiting_sides (w : b.Walls) :
    Protect.Measures (b.bothSides w) (b.bothTotals w) 2 b.d :=
  (b.waiting_side w _ (fun _ => Or.inl rfl)).combine
    (b.waiting_side w _ (fun _ => Or.inr rfl)) (by exact_mod_cast b.transfer.two)

end LinearArboricity.Payment.Setup
