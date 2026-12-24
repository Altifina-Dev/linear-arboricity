import LinearArboricity.CountTests

/-! Pair errors are summed level by level. At each step the number of
groups doubles, so the sum of the charges is strictly less than twice
the number of groups at the last level. -/

open Finset
open scoped Classical

namespace LinearArboricity.Fragments
open TagTest Scale Payment

universe u

variable {V J I W : Type u} [Fintype V] [Fintype J] [Fintype I] [Fintype W]
    {E : Type*} {T : J → I → V → Finset E} {name : E → W} {bit : E → Bool}
    {x : W → Bool} {N k q t : ℝ} {d K n : ℕ} {D : J → Task V K} {X : Finset V}
    {A : J → I → V → ℕ} {B : J → I × Bool → V → ℕ}

structure PairLog (d K : ℕ) (u v : V → V → ℝ) (r m : ℕ) : Prop where
  entries : ∃ (b : Fin r → ℝ) (D A : Fin r → V → V → ℝ),
    (∑ i, b i) ≤ 2*((m : ℝ)-1) ∧
    (∀ i x, ∑ y, |D i x y| ≤ b i * (L2 d^600/2)) ∧
    (∀ i x y, x ≠ y → |A i x y - D i x y| ≤ K/L4 d) ∧
    ∀ x y, x ≠ y → v x y = u x y + ∑ i, A i x y

omit [Fintype W] [Fintype I] [Fintype J] in
theorem PairLog.start (u : V → V → ℝ) : PairLog d K u u 0 1 :=
  ⟨fun _ => 0,fun _ _ _ => 0,fun _ _ _ => 0,by simp,
    fun i => Fin.elim0 i,fun i => Fin.elim0 i,by simp⟩

variable {m r : ℕ} {a b c : V → V → ℝ}

omit [Fintype W] [Fintype I] [Fintype J] in
theorem PairLog.step (h : PairLog d K a b r m) (D A : V → V → ℝ)
    (hd : ∀ x, ∑ y, |D x y| ≤ (2*m)*(L2 d^600/2))
    (ha : ∀ x y, |A x y - D x y| ≤ K/L4 d)
    (hc : ∀ x y, c x y = b x y + A x y) :
    PairLog d K a c (r+1) (m*2) := by
  obtain ⟨w,q,t,hw,hq,ht,he⟩ := h.entries
  refine ⟨Fin.cons (2*(m:ℝ)) w,Fin.cons D q,Fin.cons A t,?_,?_,?_,?_⟩
  · rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero,Fin.cons_succ,Nat.cast_mul,Nat.cast_ofNat]
    linarith only [hw]
  · intro i
    refine Fin.cases ?_ (fun u => ?_) i
    · simpa only [Fin.cons_zero] using hd
    · simpa only [Fin.cons_succ] using hq u
  · intro i
    refine Fin.cases ?_ (fun u => ?_) i
    · simpa only [Fin.cons_zero] using (fun x y (_ : x ≠ y) => ha x y)
    · simpa only [Fin.cons_succ] using ht u
  · intro x y hxy
    rw [Fin.sum_univ_succ,hc,he _ _ hxy]
    simp only [Fin.cons_zero,Fin.cons_succ]
    ring

theorem Counts.log (h : Counts T name bit x A B) {cap : J → ℝ}
    (laws : Law T name k K cap N) (z : LevelTests D d q t k X T name bit x)
    (j : J) (hc : cap j ≤ 2*L2 d^600)
    (hh : PairLog d K a (joint A k j) r (Fintype.card I)) :
    PairLog d K a (joint B (k/2) j) (r+1) (Fintype.card (I × Bool)) := by
  rw [Fintype.card_prod,Fintype.card_bool]
  refine hh.step (bias (co T name bit j) k) (fun u v => pairs (co T name bit j) k u v x)
    ?_ (z.pairs j) (h.pair k j)
  intro u
  refine ((laws.level bit j).bias_sum u).trans ?_
  linarith only [mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg (α := ℝ) (Fintype.card I))]

end LinearArboricity.Fragments
