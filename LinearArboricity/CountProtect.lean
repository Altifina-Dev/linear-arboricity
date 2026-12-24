import LinearArboricity.CountTotal
import LinearArboricity.WaitingTagMeasures

/-! The density at each body and group supplies one more protected
measure. Counting nonzero tags yields an overlap bound independent
of the number of bodies. -/

open Finset
open scoped Classical

namespace LinearArboricity.Fragments
open TagTest Scale Payment

universe u

variable {V J I W : Type u} [Fintype V] [Fintype J] [Fintype I] [Fintype W]
    {E : Type*} {T : J → I → V → Finset E} {name : E → W} {bit : E → Bool}
    {x : W → Bool} {N k q t : ℝ} {d K n : ℕ} {D : J → Task V K} {X : Finset V}
    {A : J → I → V → ℕ} {B : J → I × Bool → V → ℕ}

open Body Waiting

variable {M : J → V → ℕ} {r : ℕ}

structure Source (D : J → Task V K) (M : J → V → ℕ) (d : ℕ) : Prop where
  union : ∀ j, (D j).A ∪ (D j).B = verts (D j).J
  apart : ∀ j, Disjoint (D j).A (D j).B
  panels : ∀ j, Panels (D j)
  balanced : ∀ j, Balanced (D j).J d K (M j)
  size : ∀ j v, M j v ≤ (D j).J.degree v
  overlap : ∀ v, ∑ j, M j v ≤ d

theorem Book.protect (h : Book D M d q t A k r) (hh : Subjects D d q t)
    (hr : (r:ℝ) ≤ L2 d ^ 2) (s : Source D M d) :
    Protect.Measures (fun p : J × I => density A k p.1 p.2)
      (fun p => 2 * weight d (D p.1).J) 1 d := by
  refine ⟨fun p v => density_bound h.positive (h.enough p.1 p.2 v),?_,?_,?_⟩
  · rintro ⟨j,i⟩
    have hu := h.mass hh hr j i (s.union j) (s.apart j) (s.balanced j) (s.size j)
    change ∑ v, (A j i v : ℝ)/(2*k) ≤ 2*weight d (D j).J
    rw [← Body.sum_div,div_le_iff₀ (mul_pos (by norm_num) h.positive)]
    linarith only [hu]
  · intro p
    have hu := weight_large hh.large (hh.sites p.1).expander
    linarith only [hu,pow_nonneg (zero_le_one.trans hh.large.growth.log_degree.le) 12]
  · intro v
    rw [pow_one]
    let F (p : J × I) := A p.1 p.2 v
    let U := univ.filter (fun p : J × I => 0 < density A k p.1 p.2 v)
    have hu : ∑ p, F p ≤ d := by
      unfold F
      rw [Fintype.sum_prod_type]
      simp_rw [h.total]
      exact s.overlap v
    apply le_trans _ ((sum_le_sum_of_subset (subset_univ U)).trans hu)
    have hh' : U.card = ∑ _p ∈ U, 1 := by simp
    rw [hh']
    refine sum_le_sum fun p hp => ?_
    have ht := (mem_filter.mp hp).2
    exact Nat.one_le_iff_ne_zero.mpr fun he => by
      change A p.1 p.2 v = 0 at he
      simp [density,he] at ht

end LinearArboricity.Fragments
