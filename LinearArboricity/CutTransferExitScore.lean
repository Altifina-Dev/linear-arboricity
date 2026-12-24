import LinearArboricity.CutTransferExitTag
import LinearArboricity.WaitingScoreSchedule

/-!
The score in either child of a cost-two group. The tag tests are on
the actual original positions at retained sample vertices. Their
disjointness follows from their locations.
-/

open Finset SimpleGraph Real
open scoped Classical

namespace LinearArboricity.Terminal.Outlet
open Payment Cycles.StageRanks Directions Scale Project

universe u

variable {V J W U : Type u} {E : Type*} [Fintype V] [Fintype J] [Fintype W]
    [Fintype U] [Fintype E] {G : W → SimpleGraph V} {T Z : Finset (W × V)}
    {D : Input (W × V) E U} {tags : J → W → V → Finset E}
    {p : W × V → W × V → Bool} {P : U → J} {w : J → ℝ} {Q : Finset (Option U)}
    {k d : ℕ} {q t β ε : ℝ} {task : J → Payment.Task V k} {X : Finset V}
    {C : W → Bool → SimpleGraph V} {z : E → Bool}
    {F : Fin k → SimpleGraph V} {b : J → Fin k → V → ℕ} {j : Fin k}
    {A : Finset J} {i : W} {v : V} {α : Bool}

variable {Y : Type u} {a : Y}
    {B : Y → ↥T → Finset E} {sample : Y → Finset ↥T} {σ : Y → ↥T → ℝ} {err : Y → ℝ}

noncomputable def kept (sample : Y → Finset ↥T) (Z : Finset (W × V)) (a : Y) :=
  (sample a).filter fun x ↦ x.val ∈ Z

noncomputable def read (sample : Y → Finset ↥T) (Z : Finset (W × V)) (B : Y → ↥T → Finset E)
    (a : Y) := (kept sample Z a).biUnion (B a)

omit [Fintype W] [Fintype V] [Fintype U] [Fintype E] in
lemma blocks_disjoint (hb : ∀ x ∈ sample a, ∀ e ∈ B a x, (D.place e).1 = x.val)
    (Z : Finset (W × V)) :
    ((kept sample Z a) : Set ↥T).PairwiseDisjoint (B a) := by
  intro x hx y hy hn
  exact disjoint_left.mpr fun e h h' ↦ hn (Subtype.ext
    ((hb x (mem_filter.mp hx).1 e h).symm.trans (hb y (mem_filter.mp hy).1 e h')))

omit [Fintype J] in
lemma score_child (h : Project.Result G D tags p P w Z Q d k q t β ε task X C z)
    (hc : C i α = F j)
    (hs : ∀ x ∈ sample a, x.val.1 = i)
    (hb : ∀ x ∈ sample a, ∀ e ∈ B a x, (D.place e).1 = x.val)
    (hm : ∀ x ∈ sample a, ((B a x).filter fun e ↦ z e = α).card = ∑ l ∈ A, b l j x.val.2)
    (hr : ∀ x ∈ sample a, ∀ u, Returning (F j) (occupied b j A) (window d) x.val.2 u →
      p (i,x.val.2) (i,u) = true) :
    (∑ e ∈ (read sample Z B a).filter (fun a ↦ z a = α), pointsAt D e) ≤
      ((starts F b j A d).card:ℝ) := by
  let U := kept sample Z a
  let loc (x : ↥T) := x.val.2
  have he : Set.InjOn loc U := by
    intro x hx y hy hxy
    exact Subtype.ext (Prod.ext
      ((hs x (mem_filter.mp hx).1).trans (hs y (mem_filter.mp hy).1).symm) hxy)
  rw [sum_filter,read,sum_biUnion (blocks_disjoint hb Z)]
  refine le_trans (sum_le_sum (g := fun x ↦ if loc x ∈ starts F b j A d then 1 else 0)
    (fun x hx ↦ ?_)) ?_
  · obtain ⟨hx,hz⟩ := mem_filter.mp hx
    have hh : x.val = (i,x.val.2) := Prod.ext (hs x hx) rfl
    rw [← sum_filter]
    exact one_start h hc (hh ▸ hz) (B a x) (fun e he ↦ (hb x hx e he).trans hh)
      (hm x hx) (hr x hx)
  · rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
    apply Nat.cast_le.mpr
    exact card_le_card_of_injOn loc (fun x hx ↦ (mem_filter.mp hx).2)
      (he.mono (filter_subset _ _))

omit [Fintype W] [Fintype V] [Fintype E] [Fintype J] in
lemma kept_score (h : Awards T σ sample P β ε Z Q)
    (hb : ∀ x ∈ sample a, ∀ e ∈ B a x, (D.place e).1 = x.val)
    (hg : ∀ x ∈ sample a, σ a x = ∑ e ∈ B a x, pointsAt D e)
    (ok : Scores.OK (read sample Z B) (fun _ ↦ pointsAt D) err z) (α : Bool) :
    β/2 * (∑ x ∈ sample a, σ a x) / 2 - err a ≤
      ∑ e ∈ (read sample Z B a).filter (fun e ↦ z e = α), pointsAt D e := by
  have he : (∑ x ∈ sample a, if x.val ∈ Z then σ a x else 0) =
      ∑ e ∈ read sample Z B a, pointsAt D e := by
    rw [← sum_filter,read,sum_biUnion (blocks_disjoint hb Z)]
    exact sum_congr rfl fun x hx ↦ hg x (mem_filter.mp hx).1
  have hh : β/2 * (∑ x ∈ sample a, σ a x) ≤ ∑ e ∈ read sample Z B a, pointsAt D e := by
    rw [← he]
    refine (h.reward a).trans_eq (sum_congr rfl fun x _ ↦ ?_)
    split_ifs <;> rfl
  have hu := (abs_le.mp (ok.split a α)).1
  linarith only [hu,hh]

end LinearArboricity.Terminal.Outlet
