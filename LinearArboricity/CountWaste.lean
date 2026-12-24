import LinearArboricity.CountBlock
import LinearArboricity.CountProtect

/-! A bound on the blocked mass, including all newly blocked
vertices of the current level. -/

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

open Real

theorem side_tiny (h : Pool.Large d) {w z : ℝ} (hz : 0 ≤ z)
    (hw : z / L2 d ^ 12 ≤ w) :
    L2 d^12 / L4 d * z ≤ 1 / log d ^ 3 * w := by
  have hp := h.regular.pos
  have hl := h.pos
  have hd := zero_lt_one.trans h.growth.log_degree
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hw (by positivity))
  have hh : L2 d ^ 24 * log d ^ 3 ≤ L4 d := by
    refine le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hd.le h.log 3)
      (pow_nonneg hp.le 24)) ?_
    rw [← pow_add]
    exact (pow_le_pow_right₀ h.regular.one (by decide : 24+3 ≤ 5000)).trans h.separate
  field_simp
  linarith only [mul_le_mul_of_nonneg_right hh hz]

def Waste (D : J → Task V K) (A : J → I → V → ℕ) (k : ℝ)
    (d : ℕ) (X : Finset V) (w : ℝ) :=
  ∀ j i, ∑ v ∈ X, density A k j i v ≤ w * weight d (D j).J

variable {w a : ℝ} {Y : Finset V}

theorem Waste.next (z : Waste D A k d X w)
    (p : Book D M d q t A k r) (s : Source D M d) (hh : Subjects D d q t)
    (h : Counts T name bit x A B) (tests : LevelTests D d q t k X T name bit x)
    (hx : X ⊆ Y)
    (ha : ∀ j i, ∑ v ∈ Y \ X, density A k j i v ≤ a * (2*weight d (D j).J)) :
    Waste D B (k/2) d Y (w+2/log d^3+4*a) := by
  rintro j ⟨i,b⟩
  let f := density B (k/2) j (i,b)
  have he := p.block h tests j i b (s.union j) (s.apart j)
  have hu := side_tiny hh.large (Nat.cast_nonneg _)
    ((hh.sites j).expander.weight_le hh.large.regular)
  have ht := sum_le_sum (s := Y \ X) (fun v _ => h.factor j i b v p.positive)
  rw [← mul_sum] at ht
  change ∑ v ∈ Y, f v ≤ _
  rw [← sum_sdiff hx]
  unfold f
  rw [show (2:ℝ)/log d^3 = 2*(1/log d^3) by ring]
  linarith only [he,hu,ht,z j i,ha j i]

end LinearArboricity.Fragments
