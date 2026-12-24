import LinearArboricity.WalkMass
import LinearArboricity.Kernel

/-! The walk on a graph of flexible edges, including any number of stubs
at each copy. Transfers increase the number of stubs but leave h unchanged. -/

open Finset SimpleGraph
open scoped Classical

namespace LinearArboricity.Diffusion

universe u

variable {V : Type u} [Fintype V] {F H : SimpleGraph V} {h z d u : V → ℝ}
    {α : ℝ} {m n : ℕ}

structure Flexible (F : SimpleGraph V) (h : V → ℝ) : Prop where
  unit : ∀ x, 1 ≤ h x
  degree : ∀ x, (F.degree x : ℝ) ≤ h x

noncomputable def walk (F : SimpleGraph V) (h : V → ℝ) (x y : V) :=
  if F.Adj x y then 1 / h x else 0

theorem Flexible.pos (a : Flexible F h) (x) : 0 < h x := lt_of_lt_of_le zero_lt_one (a.unit x)

theorem walk_sum (F : SimpleGraph V) (h : V → ℝ) (x : V) (U : Finset V) :
    ∑ y ∈ U, walk F h x y = (U ∩ F.neighborFinset x).card * (1 / h x) := by
  unfold walk
  rw [← sum_filter,show U.filter (F.Adj x) = U ∩ F.neighborFinset x by ext; simp]
  simp

theorem walk_apply (F : SimpleGraph V) (h z : V → ℝ) (x : V) :
    act (walk F h) z x = (1 / h x) * ∑ y ∈ F.neighborFinset x, z y := by
  unfold act walk
  simp only [ite_mul,zero_mul,← sum_filter,← mul_sum]
  rw [show univ.filter (F.Adj x) = F.neighborFinset x by ext; simp]

theorem Flexible.chain (a : Flexible F h) : Chain (walk F h) h := by
  refine ⟨?_,?_,a.pos,?_⟩
  · intro x y
    have := a.pos x
    unfold walk
    split <;> positivity
  · intro x
    rw [walk_sum,univ_inter,card_neighborFinset_eq_degree,← mul_div_assoc,mul_one]
    exact (div_le_one (a.pos x)).mpr (a.degree x)
  · intro x y
    by_cases hxy : F.Adj x y
    · simp [walk,hxy,hxy.symm,(a.pos x).ne',(a.pos y).ne']
    · simp [walk,hxy,show ¬ F.Adj y x from fun hh => hxy hh.symm]

theorem Flexible.reduce (a : Flexible F h) (hle : H ≤ F) :
    Flexible H h ∧ ∀ x y, walk H h x y ≤ walk F h x y := by
  refine ⟨⟨a.unit,fun x => (Nat.cast_le.mpr (degree_le_of_le hle)).trans (a.degree x)⟩,?_⟩
  intro x y
  by_cases hh : H.Adj x y
  · simp [walk,hh,hle hh]
  · rw [walk,if_neg hh]
    exact a.chain.nonneg x y

end LinearArboricity.Diffusion
