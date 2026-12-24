import LinearArboricity.PoolArcs
import LinearArboricity.PoolTail

/-! The tests grouped by expander and by ball. -/

open Finset SimpleGraph Real
open scoped Classical

namespace LinearArboricity.Pool
open Body Scale

universe u

variable {V : Type u} [Fintype V] {I : Type*} [Fintype I] {G J : SimpleGraph V}
    {d : ℕ} {p : Option I → ℝ} {t : I → ℝ} {last : I}

noncomputable def cap (d : ℕ) := ⌈L2 d ^ 3000⌉₊

structure Sizes (d : ℕ) : Prop where
  ready : Body.Ready d
  growth : Growth 33 d
  large : (32 : ℝ) ≤ n0 d
  dom : d ≤ n0 d
  log : 1 ≤ Real.log (n0 d)
  cap : 1024 * Real.log (n0 d) ≤ Pool.cap d
  last : (d : ℝ) ^ (0.01 : ℝ) < d
  four : 1 ≤ L4 d

structure Valid (d : ℕ) (p : Option I → ℝ) (t : I → ℝ) (last : I) : Prop where
  law : Law p
  sizes : Sizes d
  count : Fintype.card I ≤ n0 d
  fraction : ∀ i, p (some i) = t i / ((d : ℝ) - 1)
  tail : ∀ i, 256 * L4 d ^ 2 * log (n0 d) ≤ t i
  cut : ∀ i, 1024 * log (n0 d) ≤ p (some i) * rate d
  small : p (some last) * (d : ℝ) ^ (0.01 : ℝ) ≤ 1

abbrev Draw (V : Type u) (I : Type*) := Sym2 V → Option I

def DegreeTest (J : SimpleGraph V) (d : ℕ) (p : Option I → ℝ) (t : I → ℝ)
    (i : I) (v : V) (S : Finset V) (x : Draw V I) : Prop :=
  Close (t i) (L4 d) (p (some i) * between J {v} S) (between (select J x (some i)) {v} S)

def CutTest (J : SimpleGraph V) (p : Option I → ℝ) (i : I) (X : Finset V)
    (x : Draw V I) : Prop :=
  X.card ≤ (verts J \ X).card →
    (p (some i) * between J X (verts J \ X)) / 2 ≤
      between (select J x (some i)) X (verts J \ X)

def StageTest (J : SimpleGraph V) (d : ℕ) (p : Option I → ℝ) (t : I → ℝ)
    (W : Finset V) (i : I) (x : Draw V I) : Prop :=
  (∀ v ∈ verts J, DegreeTest J d p t i v univ x ∧ DegreeTest J d p t i v W x) ∧
  ∀ X ⊆ verts J, X.Nonempty → CutTest J p i X x

def SparseTest (G : SimpleGraph V) (d : ℕ) (last : I) (X : Finset V) (x : Draw V I) : Prop :=
  (X.card : ℝ) ≤ (d : ℝ) ^ (0.01 : ℝ) →
    inc (select G x (some last)) X ≤ cap d * X.card

lemma Valid.degree (h : Valid d p t last) (hg : Bounded J d) (i : I)
    (v : V) (S : Finset V) :
    chance p (fun x => ¬ DegreeTest J d p t i v S x) ≤ 2 * tiny (n0 d) := by
  have he : p (some i) * ∑ e, coeff J {v} S e ≤ t i := by
    rw [coeff_sum, between_singleton]
    have hc : (degIn J S v : ℝ) ≤ (d : ℝ) - 1 := by
      rw [le_sub_iff_add_le]
      exact_mod_cast (show degIn J S v + 1 ≤ d from Nat.succ_le_of_lt
        ((show degIn J S v ≤ J.degree v from card_le_card inter_subset_left).trans_lt (hg v)))
    refine (mul_le_mul_of_nonneg_left hc (h.law.pos _)).trans ?_
    rw [h.fraction, div_mul_cancel₀ _ h.sizes.ready.denom.ne']
  have hh := h.law.close _ (coeff_bound J {v} S) _ h.sizes.four (h.tail i) he
  simp_rw [coeff_sum, draw_eq] at hh
  exact hh

lemma Valid.expand (h : Valid d p t last) (e : Expander J d) (i : I)
    (X : Finset V) (hx : X ⊆ verts J) :
    chance p (fun x => ¬ CutTest J p i X x) ≤ tiny (n0 d) ^ X.card := by
  by_cases hc : X.card ≤ (verts J \ X).card
  · have hd : Disjoint X (verts J \ X) :=
      disjoint_left.mpr fun _ hy hz => (mem_sdiff.mp hz).2 hy
    have hu : X ∪ (verts J \ X) = verts J := union_sdiff_of_subset hx
    have he := e.expand X _ hd hu hc
    rw [cut_eq_between hd hu] at he
    have ht : 1024 * log (n0 d) * X.card ≤ p (some i) * ∑ e, coeff J X (verts J \ X) e := by
      rw [coeff_sum]
      linarith only [mul_le_mul_of_nonneg_right (h.cut i) (Nat.cast_nonneg X.card),
        mul_le_mul_of_nonneg_left he (h.law.pos (some i))]
    have hh := h.law.cut _ (coeff_bound J X (verts J \ X)) _ ht
    simp_rw [coeff_sum, draw_eq] at hh
    simpa only [CutTest, hc, true_implies] using hh
  · simp [CutTest, hc, chance, LocalLemma.mean]
    exact pow_nonneg (tiny_pos _).le _

lemma Valid.sparse (h : Valid d p t last) (G : SimpleGraph V) (X : Finset V) :
    chance p (fun x => ¬ SparseTest G d last X x) ≤ tiny (n0 d) ^ X.card := by
  by_cases hc : (X.card : ℝ) ≤ (d : ℝ) ^ (0.01 : ℝ)
  · have ht : p (some last) * ∑ e, coeff G X X e ≤ X.card := by
      rw [coeff_sum]
      have he : (between G X X : ℝ) ≤ (X.card : ℝ) * X.card := by
        exact_mod_cast between_le G X X
      have hh := (mul_le_mul_of_nonneg_left hc (h.law.pos (some last))).trans h.small
      linarith only [mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg X.card),
        mul_le_mul_of_nonneg_left he (h.law.pos (some last))]
    have hh := h.law.sparse _ (coeff_bound G X X) _ ht h.sizes.log h.sizes.cap
    simp_rw [draw_eq] at hh
    simpa only [SparseTest, hc, true_implies, inc, Nat.cast_le, ← Nat.cast_mul] using hh
  · simp [SparseTest, hc, chance, LocalLemma.mean]
    exact pow_nonneg (tiny_pos _).le _

end LinearArboricity.Pool
