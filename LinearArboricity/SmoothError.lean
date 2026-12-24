import LinearArboricity.Reach
import LinearArboricity.CoinMargins

/-! The normalized error after the walk as one centered sum.
S y contains precisely the assigned edges at copy y. -/

open Finset Real SimpleGraph
open scoped Classical

namespace LinearArboricity.Splitting
open Diffusion Body

universe u

variable {V J : Type u} [Fintype V] [Fintype J] {F : SimpleGraph V} {h : V → ℝ}
    {S : V → Finset J} {D K : ℕ} {a b : ℝ} {x : V}

noncomputable def sites (S : V → Finset J) (j : J) :=
  univ.filter fun y => j ∈ S y

noncomputable def region (F : SimpleGraph V) (S : V → Finset J) (n : ℕ) (x : V) :=
  (ball F x n).biUnion S

noncomputable def coeff (F : SimpleGraph V) (h : V → ℝ) (S : V → Finset J)
    (n : ℕ) (x : V) (j : J) :=
  ∑ y ∈ sites S j, steps (walk F h) n x y / h y

omit [Fintype J] in
theorem exchange (S : V → Finset J) (f : J → ℝ) (h : V → ℝ) (x : V)
    (F : SimpleGraph V) (n : ℕ) :
    (∑ j ∈ region F S n x, coeff F h S n x j * f j) =
      ∑ y, (steps (walk F h) n x y / h y) * ∑ j ∈ S y, f j := by
  simp only [coeff,sites,sum_mul,sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro y _
  by_cases hy : y ∈ ball F x n
  · have hs : S y ⊆ region F S n x := fun j hj => mem_biUnion.mpr ⟨y,hy,hj⟩
    simp only [ite_mul,zero_mul,← sum_filter]
    rw [show (region F S n x).filter (· ∈ S y) = S y from by
      ext j; exact mem_filter.trans ⟨fun h => h.2,fun h => ⟨hs h,h⟩⟩,mul_sum]
  · have hh : steps (walk F h) n x y = 0 := of_not_not fun hn => hy (reachable hn)
    simp [hh]

noncomputable def initialError (S : V → Finset J) (h : V → ℝ) (α : ℝ)
    (u : J → Bool) (x : V) := centered α (S x) (fun _ => 1) u / h x

omit [Fintype J] in
theorem smooth (S : V → Finset J) (h : V → ℝ) (α : ℝ) (u : J → Bool)
    (F : SimpleGraph V) (n : ℕ) (x : V) :
    centered α (region F S n x) (coeff F h S n x) u =
      act (steps (walk F h) n) (initialError S h α u) x := by
  unfold centered
  rw [exchange]
  refine sum_congr rfl fun y _ => ?_
  simp only [initialError,centered,one_mul,div_eq_mul_inv]
  ring

end LinearArboricity.Splitting
