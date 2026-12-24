import LinearArboricity.PrimeVarianceAggregate
import LinearArboricity.PaymentBoardCourse
import LinearArboricity.CourseLimits
import LinearArboricity.PaymentReservoir

/-! Convert a set of expander indices to its underlying graph
family. The estimates on tags are stated with the actual incidence
counts of that set of indices in any fixed group. -/

open Finset SimpleGraph Real
open scoped Classical

namespace LinearArboricity.Channel
open Payment Fragments Scale Body Waiting

universe u

variable {V I : Type u} [Fintype V] [Fintype I] {b : Setup V} {i : b.Time}
    {s : Position b i.val} {D : b.Tasks i} {k r : ℕ} {A : b.BodyID → I → V → ℕ}
    {B : Finset b.BodyID}

lemma underlying_sub (B : Finset b.BodyID) : B.image Subtype.val ⊆ b.P := by
  rintro _ he
  obtain ⟨j,_,rfl⟩ := mem_image.mp he
  exact j.property

lemma underlying_total (m : Matches (i := i) b.P b.Q s.D D) (B : Finset b.BodyID) :
    total b.d (B.image Subtype.val) = ∑ t ∈ B, weight b.d (D t).J := by
  unfold total
  rw [sum_image (fun _ _ _ _ he => Subtype.ext he)]
  simp_rw [m.body]

lemma underlying_mass (m : Matches (i := i) b.P b.Q s.D D) (B : Finset b.BodyID) (v : V) :
    mass b.d (B.image Subtype.val) v = ∑ t ∈ B, share b.d (D t).J v := by
  unfold mass
  rw [sum_image (fun _ _ _ _ he => Subtype.ext he)]
  simp_rw [m.body]

lemma total_nonneg (d : Pool.Large b.d) (B : Finset b.BodyID) :
    0 ≤ total b.d (B.image Subtype.val) :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => share_nonneg d.regular _ _

lemma indices_small (hb : total b.d (B.image Subtype.val) ≤ 2*b.d) :
    B.card ≤ ⌊L2 b.d^25⌋₊ := by
  unfold total at hb
  rw [sum_image (fun _ _ _ _ he => Subtype.ext he)] at hb
  have hh := (sum_le_sum (s := B) (fun j _ => (b.expander j).lower b.large.regular)).trans hb
  rw [sum_const,nsmul_eq_mul,← mul_div_assoc,div_le_iff₀ (pow_pos b.large.regular.pos _)] at hh
  have hs : (B.card:ℝ) ≤ 2 * L2 b.d ^ 24 :=
    (mul_le_mul_iff_left₀ b.large.regular.dpos).mp (by linarith only [hh])
  apply Nat.le_floor
  rw [show 25 = 24+1 by rfl,pow_succ]
  refine hs.trans ?_
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left (by linarith only [b.large.regular.scale])
    (pow_nonneg b.large.regular.pos.le _)

omit [Fintype I] in
lemma family_add (A : b.BodyID → I → V → ℕ) (k : ℕ) (B : Finset b.BodyID) (j : I) (v : V) :
    family A k B j v = ((∑ t ∈ B, A t j v : ℕ):ℝ)/(2*k) := by
  rw [Nat.cast_sum,Body.sum_div]
  rfl

theorem variance (m : Matches (i := i) b.P b.Q s.D D)
    (h : Book D (fun j => b.tags j i) b.d (b.quota i) (b.time i) A k r)
    (f : FamilyBook D (fun j => b.tags j i) b.d ⌊L2 b.d^25⌋₊ A k)
    (hr : 2^r*k = b.ks.get i) (hk : log b.w / 2 ≤ k)
    (j : I) (hb : total b.d (B.image Subtype.val) ≤ 2*b.d) :
    let W := total b.d (B.image Subtype.val)
    |(∑ v, family A k B j v) - W| ≤ L4 b.d ^ (-(1:ℝ)/2) * W ∧
    |(∑ v, family A k B j v) - W| ≤ iota b.w * W ∧
    (∑ v, ((∑ t ∈ B, A t j v : ℕ):ℝ)) ≤ 201/100 * k * W ∧
    ∑ v, (family A k B j v - mass b.d (B.image Subtype.val) v)^2 ≤ iota b.w ^ 2 * W := by
  have hp := h.positive
  have hd := (stages_depth hr (by exact_mod_cast hp)).2.2.2
  have hi := Prime.inverse_cost b
  have hs := s.subjects m
  have ho := course_source m
  have hn := total_nonneg b.large B
  have ht := h.family_error hs ho hd B j
  rw [← underlying_total m] at ht
  have hu : 3 * Fragments.fee b.d ≤ iota b.w := by
    have hh := (Fragments.fee_bound b.large).trans (pow_le_pow_left₀
      (div_nonneg zero_le_one b.large.regular.pos.le) hi 2)
    linarith only [hh,Fragments.fee_nonneg b.large,b.scales.iota_pos,
      mul_le_mul_of_nonneg_right b.scales.iota_bound b.scales.iota_pos.le]
  have hl := ht.trans (mul_le_mul_of_nonneg_right hu hn)
  refine ⟨ht.trans (mul_le_mul_of_nonneg_right (fee_root b.large) hn),hl,?_,?_⟩
  · have hh : ∑ v, family A k B j v ≤ 201/200 * total b.d (B.image Subtype.val) := by
      linarith only [(abs_le.mp hl).2,hn,mul_le_mul_of_nonneg_right b.scales.iota_bound hn]
    simp_rw [family_add] at hh
    rw [← Body.sum_div,div_le_iff₀ (by positivity)] at hh
    linarith only [hh]
  · simp_rw [underlying_mass m,underlying_total m]
    exact f.variance hs ho (indices_small hb) j b.scales.positive hk
      (by linarith only [b.scales.threshold,b.low]) hi

end LinearArboricity.Channel
