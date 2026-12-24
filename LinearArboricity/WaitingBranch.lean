import LinearArboricity.WaitingLocal

/-! Rounding along a branch of the splitting tree. This includes the
eight-unit error for virtual degrees in (S2) and the socket count (S6). -/

open Finset SimpleGraph Real
open scoped Classical

namespace LinearArboricity.Waiting
open Body

universe u

/-- Starting with cost q and count x, each step scales the cost exactly
and rounds the total of the two copy counts. -/
inductive Branch (q x : ℕ) : ℕ → ℕ → Prop where
  | start : Branch q x q x
  | child {k y l z : ℕ} (h : Branch q x k y) (a : ℝ)
      (lo : 0 ≤ a) (hi : a ≤ 3 / 4) (cost : (l : ℝ) = a * k)
      (round : |(z : ℝ) - a * y| ≤ 2) : Branch q x l z

variable {q d k x y r : ℕ} {c w : ℝ}

lemma Branch.copies (h : Branch q x k y) (a : ℝ)
    (lo : 0 ≤ a) (hi : a ≤ 3 / 4) {l m n p s : ℕ} (cost : (l : ℝ) = a * k)
    (hy : y = m + n) (hp : |(p : ℝ) - a * m| ≤ 1) (hs : |(s : ℝ) - a * n| ≤ 1) :
    Branch q x l (p+s) := by
  refine h.child a lo hi cost ?_
  rw [hy, Nat.cast_add, Nat.cast_add, abs_le]
  rw [abs_le] at hp hs
  constructor <;> linarith only [hp.1, hp.2, hs.1, hs.2]

lemma Branch.bound (h : Branch q x k y) (hx : |(x : ℝ) - q * c| ≤ 8) :
    |(y : ℝ) - k * c| ≤ 8 := by
  induction h with
  | start => exact hx
  | child h a lo hi cost round ih =>
    rw [cost, abs_le]
    rw [abs_le] at ih round
    constructor <;> linarith only [hi, round.1, round.2,
      mul_le_mul_of_nonneg_left ih.1 lo, mul_le_mul_of_nonneg_left ih.2 lo]

lemma Branch.upper (h : Branch q x k y) (hx : (x : ℝ) ≤ q * c + 8) :
    (y : ℝ) ≤ k * c + 8 := by
  induction h with
  | start => exact hx
  | child h a lo hi cost round ih =>
    rw [cost]
    linarith only [hi, (abs_le.mp round).2, mul_le_mul_of_nonneg_left ih lo]

lemma Branch.sockets (h : Branch q x k y) (he : d = 2 * q + 1)
    (hq : 1 ≤ q) (hw : 0 < w) (hx : (x : ℝ) ≤ d / w) :
    (y : ℝ) ≤ 3 * k / w + 8 := by
  have hh : (x : ℝ) ≤ q * (3 / w) + 8 := by
    rw [← mul_div_assoc]
    have hu : (d : ℝ) ≤ q * 3 := by exact_mod_cast (show d ≤ q * 3 by omega)
    linarith only [hx, div_le_div_of_nonneg_right hu hw.le]
  simpa only [← mul_div_assoc, mul_comm (k : ℝ) (3 : ℝ)] using h.upper hh

variable {V : Type u} [Fintype V] {J : SimpleGraph V} {ks : List ℕ}
    {F : Option (Fin ks.length) → SimpleGraph V}

lemma Branch.close (he : d = 2 * q + 1) (hq : 1 ≤ q)
    (v : V) (h : Branch q (J.degree v) k y) :
    |(y : ℝ) - 2 * k * share d J v| ≤ 8 := by
  have hq' : 0 < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
  have he' : (d : ℝ) - 1 = 2 * q := by rw [he]; push_cast; ring
  have hh : (J.degree v : ℝ) = q * (2 * share d J v) := by
    rw [share, he']
    field_simp
  have hu := h.bound (show |(J.degree v : ℝ) - q * (2 * share d J v)| ≤ 8 by
    rw [← hh, sub_self, abs_zero]; norm_num)
  rw [← mul_assoc, mul_comm (k : ℝ) (2 : ℝ)] at hu
  exact hu

theorem Tagged.of_branches (he : d = 2 * q + 1) (hq : 1 ≤ q)
    (hp : joined F univ = J) (ha : Apart F univ)
    (hc : ∀ i v, Branch q (J.degree v) (ks.get i) ((F (some i)).degree v))
    (hr : ∀ v, Branch q (J.degree v) r ((F none).degree v)) :
    Tagged J d r ks (fun i v => (F (some i)).degree v) (fun v => (F none).degree v) :=
  Tagged.of_edges hp ha (fun i v => Branch.close he hq v (hc i v))
    (fun v => Branch.close he hq v (hr v))

end LinearArboricity.Waiting
