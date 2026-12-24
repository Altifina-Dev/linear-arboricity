import LinearArboricity.CountBook

/-! Initial discrepancy of tag frequencies and the initial state
of the branch tests. -/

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

theorem first_error (h : Subjects D d q t)
    (j : J) (hb : Balanced (D j).J d K (M j)) (v : V) :
    |startDensity K M j v - share d (D j).J v| ≤ 4 / Stage.minimum d := by
  have hp : (0:ℝ) < Stage.minimum d :=
    (pow_pos h.large.pos _).trans_le (Stage.minimum_bound d)
  have hc : (Stage.minimum d : ℝ) ≤ K := Nat.cast_le.mpr h.minimum
  have hk := hp.trans_le hc
  refine le_trans ?_ (div_le_div_of_nonneg_left (by norm_num) hp hc)
  have ht := hb.close v
  have hx : startDensity K M j v - share d (D j).J v =
      (M j v - 2*(K:ℝ) * share d (D j).J v)/(2*K) := by
    unfold startDensity
    field_simp
  rw [hx,abs_div,abs_of_pos (by positivity : 0 < 2*(K:ℝ))]
  rw [div_le_div_iff₀ (by positivity) hk]
  linarith only [mul_le_mul_of_nonneg_right ht hk.le]

theorem Book.start [Unique I] (h : Subjects D d q t)
    (hb : ∀ j, Balanced (D j).J d K (M j)) (he : Enough A K)
    (ho : ∀ j v, v ∉ verts (D j).J → M j v = 0)
    (hm : ∀ j i v, A j i v = M j v) :
    Book D M d q t A K 0 := by
  have hp : 0 < (K:ℝ) :=
    (pow_pos h.large.pos _).trans_le ((Stage.minimum_bound d).trans (Nat.cast_le.mpr h.minimum))
  refine ⟨hp,by simp,he,?_,ho,?_,?_,?_⟩
  · intro j v
    simp [hm]
  · intro j i Y s hy g hg
    have hh : density A K j i = startDensity K M j := by ext; simp [density,startDensity,hm]
    rw [hh]
    exact .start
  · intro j
    have hh : joint A K j = opening K M j := by ext; simp [joint,opening,hm]
    rw [hh,Fintype.card_unique]
    exact .start _
  · intro j i b
    apply Cut.Draw.Log.start
    intro v
    change |density A K j i v.val - _| ≤ _
    rw [density,hm]
    exact first_error h j (hb j) _

end LinearArboricity.Fragments
