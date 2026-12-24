import LinearArboricity.PrimeVarianceCost

/-! The two scalar tests and the small-family test imply both
estimates in (variance), uniformly in the chosen group. -/

open Finset Real
open scoped Classical

namespace LinearArboricity.Fragments
open TagTest Scale Payment Body Waiting

universe u

variable {V J I : Type u} [Fintype V] [Fintype J] [Fintype I] {d K r : ℕ}
    {D : J → Task V K} {q t k : ℝ} {M : J → V → ℕ} {A : J → I → V → ℕ}

theorem Book.body_error (h : Book D M d q t A k r) (hh : Subjects D d q t)
    (s : Source D M d) (hr : (r:ℝ) ≤ L2 d ^ 2) (j : J) (i : I) :
    |(∑ v, density A k j i v) - weight d (D j).J| ≤ 3 * fee d * weight d (D j).J := by
  have hz (v : V) (hv : v ∉ verts (D j).J) :
      density A k j i v - startDensity K M j v = 0 := by
    simp [density,startDensity,h.absent j i v hv,h.outside j v hv]
  have hx := sides_sum _ _ (s.union j) (s.apart j) hz
  have hn := add_le_add (h.part_error hh hr j i _ (Or.inl rfl))
    (h.part_error hh hr j i _ (Or.inr rfl))
  have hm := (abs_add_le _ _).trans hn
  rw [← hx,sum_sub_distrib] at hm
  have hi := (abs_sum_le_sum_abs _ _).trans (opening_sum hh s j)
  rw [sum_sub_distrib] at hi
  refine (abs_sub_le _ (∑ v, startDensity K M j v) _).trans ?_
  unfold weight at *
  linarith only [hm,hi]

theorem Book.family_error (h : Book D M d q t A k r) (hh : Subjects D d q t)
    (s : Source D M d) (hr : (r:ℝ) ≤ L2 d ^ 2) (B : Finset J) (i : I) :
    |(∑ v, family A k B i v) - ∑ j ∈ B, weight d (D j).J| ≤
      3 * fee d * (∑ j ∈ B, weight d (D j).J) := by
  unfold family
  rw [sum_comm,← sum_sub_distrib,mul_sum]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => h.body_error hh s hr j i)

theorem family_open (h : Subjects D d q t) (s : Source D M d)
    {B : Finset J} (hb : B.card ≤ ⌊L2 d^25⌋₊) :
    ∑ v, ((∑ j ∈ B, startDensity K M j v) - ∑ j ∈ B, share d (D j).J v)^2 ≤
      fee d * (∑ j ∈ B, weight d (D j).J) := by
  let e (j : J) (v : V) := startDensity K M j v - share d (D j).J v
  have he (v : V) : |∑ j ∈ B, e j v| ≤ 1 := by
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun j _ => opening_error h s j v).trans ?_)
    rw [sum_const,nsmul_eq_mul]
    have hp := h.large.regular.pos
    have hl := h.large.pos
    refine (mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr hb).trans (Nat.floor_le
      (pow_nonneg hp.le _))) (by positivity)).trans ?_
    rw [← mul_div_assoc,← pow_add,div_le_iff₀ hl,one_mul]
    exact (pow_le_pow_right₀ h.large.regular.one (by decide : 25+14 ≤ 5000)).trans h.large.separate
  have hh (v : V) : (∑ j ∈ B, e j v)^2 ≤ ∑ j ∈ B, |e j v| := by
    rw [← sq_abs,sq]
    exact (mul_le_of_le_one_left (abs_nonneg _) (he v)).trans (abs_sum_le_sum_abs _ _)
  simp_rw [← sum_sub_distrib]
  refine (sum_le_sum (fun v _ => hh v)).trans ?_
  rw [sum_comm,mul_sum]
  exact sum_le_sum (fun j _ => opening_sum h s j)

omit [Fintype I] in
theorem FamilyBook.variance (f : FamilyBook D M d ⌊L2 d^25⌋₊ A k)
    (h : Subjects D d q t) (s : Source D M d)
    {B : Finset J} (hb : B.card ≤ ⌊L2 d^25⌋₊) (i : I)
    {w : ℝ} (hw : 1 < w) (hk : log w / 2 ≤ k)
    (hl : 320 * 12 ≤ log w ^ ((1 : ℝ)/4)) (hi : 1 / L2 d ≤ iota w) :
    ∑ v, (family A k B i v - ∑ j ∈ B, share d (D j).J v)^2 ≤
      iota w ^ 2 * (∑ j ∈ B, weight d (D j).J) := by
  have hn : 0 ≤ ∑ j ∈ B, weight d (D j).J :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => share_nonneg h.large.regular _ _
  have hp := h.large.regular.pos
  have ht := (fee_bound h.large).trans (pow_le_pow_left₀ (by positivity) hi 2)
  exact ((f i B hb).transfer (by norm_num) hn (family_open h s hb)).trans
    (mul_le_mul_of_nonneg_right (variance_budget hw hk (by norm_num) hl ht) hn)

end LinearArboricity.Fragments
