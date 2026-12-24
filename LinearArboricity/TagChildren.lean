import LinearArboricity.TagPanels
import LinearArboricity.FamilyCases

/-! The analytic tests are expressed in terms of sign coordinates.
Here we return to the exact numbers of tags in the two children. -/

open Finset
open scoped Classical

namespace LinearArboricity.Fragments
open TagTest

universe u

variable {W V J I : Type u} [Fintype W] [Fintype V] [Fintype J] [Fintype I]
    {U : J → Finset V} {w : J → ℝ} {k b K N : ℝ} {n d : ℕ}
    {E : Type*} {T : J → I → V → Finset E} {name : E → W} {cap : J → ℝ}

noncomputable def child (T : J → I → V → Finset E) (name : E → W) (bit : E → Bool)
    (x : W → Bool) (j : J) (i : I) (v : V) (a : Bool) :=
  ((T j i v).filter fun e => readBit name bit x e = a).card

omit [Fintype V] [Fintype W] [Fintype J] [Fintype I] in
theorem child_sum (T : J → I → V → Finset E) (name : E → W) (bit : E → Bool)
    (x : W → Bool) (j : J) (i : I) (v : V) :
    child T name bit x j i v true + child T name bit x j i v false = (T j i v).card := by
  let f := readBit name bit x
  have he (e) : f e = false ↔ ¬f e = true := by cases f e <;> simp
  unfold child
  rw [filter_congr (s := T j i v) (fun e _ => he e)]
  rw [card_filter,card_filter,← sum_add_distrib]
  have hh : (T j i v).card = ∑ _e ∈ T j i v, (1:ℕ) := by simp
  rw [hh]
  apply sum_congr rfl
  intro e _
  change (if f e = true then 1 else 0) + (if ¬f e = true then 1 else 0) = (1:ℕ)
  cases f e <;> simp

omit [Fintype V] [Fintype J] [Fintype I] in
theorem child_diff (T : J → I → V → Finset E) (name : E → W) (bit : E → Bool)
    (x : W → Bool) (j : J) (i : I) (v : V) :
    (child T name bit x j i v true : ℝ) - child T name bit x j i v false =
    delta (co T name bit j i) x v := by
  have he (e) : sign (x (name e) == bit e) =
      (if readBit name bit x e = true then (1:ℝ) else 0) -
      (if readBit name bit x e = false then 1 else 0) := by
    unfold readBit
    cases (x (name e) == bit e) <;> norm_num [sign]
  change _ = delta (coeff (T j i) name bit) x v
  rw [delta_formula]
  simp_rw [he]
  rw [sum_sub_distrib,← sum_filter,← sum_filter]
  simp [child]

omit [Fintype V] [Fintype J] [Fintype I] in
theorem child_change (T : J → I → V → Finset E) (name : E → W) (bit : E → Bool)
    (x : W → Bool) (j : J) (i : I) (v : V) (a : Bool) (k : ℝ) :
    (child T name bit x j i v a : ℝ) / k - (T j i v).card / (2*k) =
      sign a * inc (co T name bit j i) k x v := by
  rw [← child_sum T name bit x j i v, Nat.cast_add, inc, ← child_diff]
  rw [div_eq_mul_inv,div_eq_mul_inv,div_eq_mul_inv,mul_inv]
  cases a <;> norm_num [sign] <;> ring

omit [Fintype V] [Fintype J] in
theorem child_pairs (T : J → I → V → Finset E) (name : E → W) (bit : E → Bool)
    (x : W → Bool) (j : J) (u v : V) (k : ℝ) :
    (∑ i, ∑ a, score (k/2) (child T name bit x j i u a) (child T name bit x j i v a)) =
      (∑ i, score k (T j i u).card (T j i v).card) +
        pairs (co T name bit j) k u v x := by
  have he := pair_step k x u v (co T name bit j)
    (fun i v => (child T name bit x j i v true : ℝ))
    (fun i v => (child T name bit x j i v false : ℝ))
    (child_diff T name bit x j)
  simp_rw [← Nat.cast_add,child_sum] at he
  simp_rw [Fintype.sum_bool]
  exact he

omit [Fintype J] [Fintype V] in
theorem child_out {j : J} {v : V} (ht : ∀ i, T j i v = ∅)
    (name : E → W) (bit : E → Bool) (x : W → Bool) (u : V) (k : ℝ) :
    pairs (co T name bit j) k u v x = bias (co T name bit j) k u v ∧
    pairs (co T name bit j) k v u x = bias (co T name bit j) k v u := by
  simp [pairs,bias,pair,delta,drift,co,coeff,fiber,ht]

end LinearArboricity.Fragments
