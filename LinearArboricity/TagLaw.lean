import LinearArboricity.WaitingVariance
import LinearArboricity.WaitingProduct
import LinearArboricity.SignDecision
import LinearArboricity.DirectDecision

/-! All tags at a level are read from a common space of bits. The
number of reads at one expander is counted over all groups together,
as needed for the pair tests. -/

open Finset
open scoped Classical

namespace LinearArboricity.Fragments
open TagTest

universe u v w z a

variable {E : Type u} {V : Type v} {J : Type w} {I : Type z} {W : Type a}
    [Fintype V] [Fintype I] [Fintype J] [Fintype W]
    {T : J → I → V → Finset E} {name : E → W} {bit : E → Bool}
    {k K b N : ℝ} {cap : J → ℝ}

noncomputable def uses (T : J → I → V → Finset E) (name : E → W)
    (j : J) (i : I) (v : V) (w : W) := mult (T j i) name v w

noncomputable def co (T : J → I → V → Finset E) (name : E → W) (bit : E → Bool)
    (j : J) (i : I) (v : V) (w : W) := coeff (T j i) name bit v w

structure Law (T : J → I → V → Finset E) (name : E → W)
    (k K : ℝ) (cap : J → ℝ) (N : ℝ) : Prop where
  pos : 1 ≤ k
  cost : Fintype.card I * k = K
  positive : 0 < K
  bound : ∀ j, 0 < cap j
  space : ∀ i v, ∑ j, ((T j i v).card : ℝ) ≤ 2*k
  each : ∀ j w, ∑ i, ∑ v, (uses T name j i v w : ℝ) ≤ cap j
  total : ∀ w, ∑ j, ∑ i, ∑ v, (uses T name j i v w : ℝ) ≤ N

omit [Fintype W] [Fintype V] [Fintype I] [Fintype J] in
theorem abs_co (T : J → I → V → Finset E) (name : E → W) (bit : E → Bool)
    (j : J) (i : I) (v : V) (w : W) :
    |co T name bit j i v w| ≤ uses T name j i v w := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have he (e : E) : |sign (bit e)| = 1 := by cases h : bit e <;> norm_num [sign,h]
  simp [he,uses,mult]

theorem Law.level (h : Law T name k K cap N) (bit : E → Bool) (j : J) :
    Level (uses T name j) (co T name bit j) k (cap j) K := by
  refine ⟨?_,h.cost,h.each j,h.positive,h.bound j⟩
  intro i
  refine ⟨lt_of_lt_of_le zero_lt_one h.pos,h.bound j,abs_co T name bit j i,?_,?_⟩
  · intro v
    unfold uses
    rw [← Nat.cast_sum,counts]
    exact (single_le_sum (f := fun l => ((T l i v).card : ℝ))
      (fun _ _ => by positivity) (mem_univ j)).trans (h.space i v)
  · intro w
    exact (single_le_sum (f := fun r => ∑ v, (uses T name j r v w : ℝ))
      (fun _ _ => by positivity) (mem_univ i)).trans (h.each j w)

def Limited (T : J → I → V → Finset E) (name : E → W) (b : ℝ) :=
  ∀ i v w, ∑ j, (uses T name j i v w : ℝ) ≤ b

variable {P : Finset J} {w : ℝ}

theorem Law.family (h : Law T name k K cap N) (bit : E → Bool) (i : I)
    (hl : Limited T name b) (hb : 0 < b) (hc : ∀ j ∈ P, cap j ≤ b)
    (hp : P.Nonempty) (hw : 0 < w)
    (hs : ∑ v, ∑ j ∈ P, ((T j i v).card : ℝ) ≤ 4*k*w) :
    Family (fun v z => ∑ j ∈ P, uses T name j i v z)
      (fun v z => ∑ j ∈ P, co T name bit j i v z) k b P.card w := by
  have hh (v : V) :
      ∑ z, ((∑ j ∈ P, uses T name j i v z : ℕ) : ℝ) =
      ∑ j ∈ P, ((T j i v).card : ℝ) := by
    rw [← Nat.cast_sum,sum_comm]
    simp only [uses,counts,Nat.cast_sum]
  have hr : 0 < (P.card : ℝ) := by exact_mod_cast card_pos.mpr hp
  refine ⟨⟨lt_of_lt_of_le zero_lt_one h.pos,mul_pos hb hr,?_,?_,?_⟩,?_,?_,hb,hr,hw⟩
  · intro v z
    rw [Nat.cast_sum]
    exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => abs_co T name bit j i v z)
  · intro v
    rw [hh]
    exact (sum_le_sum_of_subset_of_nonneg (subset_univ P) (fun _ _ _ =>
      Nat.cast_nonneg _)).trans (h.space i v)
  · intro z
    simp only [Nat.cast_sum]
    rw [sum_comm]
    have hu := sum_le_sum (s := P) (fun j hj =>
      (((h.level bit j).data i).cols z).trans (hc j hj))
    rwa [sum_const,nsmul_eq_mul,mul_comm] at hu
  · intro v z
    rw [Nat.cast_sum]
    exact (sum_le_sum_of_subset_of_nonneg (subset_univ P) (fun _ _ _ =>
      Nat.cast_nonneg _)).trans (hl i v z)
  · simp_rw [hh]
    exact hs

end LinearArboricity.Fragments
