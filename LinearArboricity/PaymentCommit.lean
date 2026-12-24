import LinearArboricity.PaymentLedger

/-! Advancing the edge ledger through the split, payments and joins.
Disjointness between bodies or with earlier colors follows from the
old partition and the multiplicity equations. -/

open Finset SimpleGraph Real
open scoped Classical

namespace LinearArboricity.Payment
open Body Scale Waiting Splitting

universe u

variable {V : Type u} [Fintype V] {I : Type*} [Fintype I] {G H L M J W : SimpleGraph V}
    {d n i k : ℕ} {ks : List ℕ} {F : I → SimpleGraph V} {e : Sym2 V} {x y : V}

def rest (F B : I → SimpleGraph V) (Y : I → Fin k → SimpleGraph V) (l : I) :=
  (F l \ B l) \ joined (Y l) univ

def filled (R : Fin k → SimpleGraph V) (Y : I → Fin k → SimpleGraph V) (c : Fin k) :=
  R c ⊔ joined (fun l => Y l c) univ

variable {B : I → SimpleGraph V} {Y : I → Fin k → SimpleGraph V}
    {R : Fin k → SimpleGraph V} {C : Colors V ks}
    {A : Fin ks.length → SimpleGraph V} {j : Fin ks.length}

omit [Fintype V] in
lemma local_count (hp : ∀ l, B l ≤ F l)
    (hj : ∀ l c, Y l c ≤ F l \ B l) (ha : ∀ l, Apart (Y l) univ) (e : Sym2 V) :
    ∑ l, count (F l) e = (∑ l, count (rest F B Y l) e) + (∑ l, count (B l) e) +
      ∑ c, ∑ l, count (Y l c) e := by
  rw [sum_comm (s := univ) (t := univ) (f := fun c l => count (Y l c) e),
    ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun l _ => ?_
  have he := count_split (joined_le (F := Y l) (S := univ) (fun c _ => hj l c)) e
  rw [apart_exact (ha l)] at he
  unfold rest
  have hh := count_split (hp l) e
  omega

lemma batch_degree (h : ∀ c v, (R c).degree v + ∑ l, (Y l c).degree v ≤ 2)
    (c : Fin k) (v : V) : (filled R Y c).degree v ≤ 2 :=
  by
  convert (degree_sup (R c) (joined (fun l => Y l c) univ) v).trans
    ((Nat.add_le_add_left (degree_sum (fun l => Y l c) v) ((R c).degree v)).trans (h c v)) using 1
  unfold filled
  congr 1
  exact Subsingleton.elim _ _

omit [Fintype V] in
lemma batch_count (h : count H e + (∑ c, count (R c) e) + (∑ l, count (B l) e) +
    (∑ c, ∑ l, count (Y l c) e) ≤ 1) :
    count (H ⊔ joined B univ) e + ∑ c, count (filled R Y c) e =
    count H e + (∑ c, count (R c) e) + (∑ l, count (B l) e) +
      (∑ c, ∑ l, count (Y l c) e) := by
  have hp : ∑ l, count (B l) e ≤ 1 := by omega
  have hh : count H e + count (joined B univ) e ≤ 1 := by rw [joined_exact hp]; omega
  have he (c : Fin k) : count (filled R Y c) e = count (R c) e + ∑ l, count (Y l c) e := by
    have hu := count_here R c e
    have hv : (∑ l, count (Y l c) e) ≤ ∑ j, ∑ l, count (Y l j) e :=
      single_le_sum (f := fun c => ∑ l, count (Y l c) e) (fun _ _ => Nat.zero_le _)
      (mem_univ c)
    have hw : ∑ l, count (Y l c) e ≤ 1 := by omega
    have hx : count (R c) e + count (joined (fun l => Y l c) univ) e ≤ 1 := by
      rw [joined_exact hw]
      omega
    rw [filled,count_sup hx,joined_exact hw]
  rw [count_sup hh,joined_exact hp]
  simp_rw [he,sum_add_distrib]
  omega

namespace Ledger

variable (h : Ledger G H W A F C j.val)
include h

lemma clear {R : Fin (ks.get j) → SimpleGraph V}
    (hs : ∀ e, count H e + count (A j) e = count L e + ∑ c, count (R c) e)
    (l : I) (x y : V) (he : (F l).Adj x y) : ¬L.Adj x y := by
  intro hl
  have ha := count_here F l s(x,y)
  rw [count_eq.mpr (show s(x,y) ∈ (F l).edgeSet from he)] at ha
  have hh := h.stage s(x,y)
  rw [hs,count_eq.mpr (show s(x,y) ∈ L.edgeSet from hl)] at hh
  have := count_le G s(x,y)
  omega

theorem commit {R : Fin (ks.get j) → SimpleGraph V}
    {Y : I → Fin (ks.get j) → SimpleGraph V}
    (hs : ∀ e, count H e + count (A j) e = count L e + ∑ c, count (R c) e)
    (hr : M = L ⊔ joined B univ)
    (hp : ∀ l, B l ≤ F l)
    (hj : ∀ l c, Y l c ≤ F l \ B l) (ha : ∀ l, Apart (Y l) univ)
    (hd : ∀ c v, (R c).degree v + ∑ l, (Y l c).degree v ≤ 2) :
    Ledger G M W A (rest F B Y) (Function.update C j (filled R Y)) (j.val+1) := by
  refine ⟨?_,?_⟩
  · intro e
    have hh := h.stage e
    rw [hs,local_count hp hj ha] at hh
    have hu := count_le G e
    have he := batch_count (H := L) (R := R) (B := B) (Y := Y) (e := e) (by omega)
    rw [hr, processed_next]
    omega
  · intro l hl
    rw [prior_step] at hl
    rcases mem_insert.mp hl with rfl | hl
    · rw [Function.update_self]
      exact batch_degree hd
    · have hne : l ≠ j := by
        intro he; subst l
        exact (Nat.lt_irrefl _) (mem_filter.mp hl).2
      rw [Function.update_of_ne hne]
      exact h.degree l hl

end Ledger
end LinearArboricity.Payment
