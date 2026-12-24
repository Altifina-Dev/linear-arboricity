import LinearArboricity.CountMass

/-! The two side tests give a bound for the mass at every group,
which is the hypothesis needed to choose the next split. -/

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

theorem first_mass (h : Subjects D d q t)
    (j : J) (hb : Balanced (D j).J d K (M j)) (he : ∀ v, M j v ≤ (D j).J.degree v) :
    ∑ v, startDensity K M j v ≤ 3/2 * weight d (D j).J := by
  have hp : 0 < (K:ℝ) :=
    (pow_pos h.large.pos _).trans_le ((Stage.minimum_bound d).trans (Nat.cast_le.mpr h.minimum))
  unfold weight startDensity
  rw [mul_sum]
  apply sum_le_sum
  intro v _
  rw [div_le_iff₀ (by positivity)]
  linarith only [hb.upper h.large (h.sites j).expander h.minimum he v]

theorem Book.mass (h : Book D M d q t A k r) (hh : Subjects D d q t)
    (hr : (r:ℝ) ≤ L2 d ^ 2) (j : J) (i : I)
    (hu : (D j).A ∪ (D j).B = verts (D j).J) (ha : Disjoint (D j).A (D j).B)
    (hb : Balanced (D j).J d K (M j)) (he : ∀ v, M j v ≤ (D j).J.degree v) :
    ∑ v, (A j i v : ℝ) ≤ 4*k*weight d (D j).J := by
  have hz (v : V) (hv : v ∉ verts (D j).J) :
      density A k j i v - startDensity K M j v = 0 := by
    simp [density,startDensity,h.absent j i v hv,h.outside j v hv]
  have hx := sides_sum _ _ hu ha hz
  have hn := add_le_add (h.part hh hr j i _ (Or.inl rfl)) (h.part hh hr j i _ (Or.inr rfl))
  rw [← hx,sum_sub_distrib] at hn
  have hi : ∑ v, density A k j i v ≤ 2*weight d (D j).J := by
    linarith only [hn,first_mass hh j hb he]
  unfold density at hi
  rw [← Body.sum_div,div_le_iff₀ (mul_pos (by norm_num) h.positive)] at hi
  linarith only [hi]

end LinearArboricity.Fragments
