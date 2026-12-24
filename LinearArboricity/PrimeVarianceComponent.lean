import LinearArboricity.PrimeVarianceShare
import LinearArboricity.PrimeDemand
import LinearArboricity.HeavyComponent

/-! A closed set of active positions either contains many free
real edges avoiding the blocked vertices or carries large weight.
Both conclusions use the graph after prescribed edges are removed. -/

open Finset SimpleGraph Real
open scoped Classical

namespace LinearArboricity.Channel
open Payment Fragments Scale Body Waiting

universe u

variable {V I : Type u} [Fintype V] [Fintype I] {b : Setup V} {i : b.Time}
    {s : Position b i.val} {D : b.Tasks i} {k r : ℕ} {A : b.BodyID → I → V → ℕ}
    {B : Finset b.BodyID}

open Potential Separation

theorem separation_cost (hs : Payment.sep b.w i.val ≤ 4*k) :
    log b.w / 2 ≤ k ∧ 1000 ≤ (k:ℝ) := by
  have hp := zero_lt_one.trans b.scales.positive
  have hh : 2000 ≤ log b.w := by
    have hu := Real.rpow_le_self_of_one_le b.scales.one (by norm_num : (1:ℝ)/4 ≤ 1)
    linarith only [hu,b.scales.threshold,b.low]
  have hl := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hp ((1:ℝ)/8))
  rw [Real.log_rpow hp] at hl
  have hu : 32 ≤ b.w ^ ((1:ℝ)/8) := by linarith only [hl,hh]
  have he : b.w ^ ((1:ℝ)/8) * b.w ^ ((1:ℝ)/8) ≤ b.w ^ exponent i.val := by
    rw [← Real.rpow_add hp]
    exact Real.rpow_le_rpow_of_exponent_le b.scales.positive.le
      (by unfold exponent; linarith only [show 0 ≤ (1:ℝ)/(i.val+4) by positivity])
  have ha := mul_le_mul_of_nonneg_right hu (Real.rpow_nonneg hp.le ((1:ℝ)/8))
  have hz : (Payment.sep b.w i.val : ℝ) ≤ 4*k := by exact_mod_cast hs
  have ht := (sep_bounds b.scales.positive i.val).2
  constructor <;> linarith only [hh,hl,he,ha,hz,ht]

variable {H F D₀ : SimpleGraph V} {X Z T U : Finset V} {rank : V → ℕ} {a : ℝ}

theorem many_or_heavy (m : Matches (i := i) b.P b.Q s.D D)
    (h : Book D (fun j => b.tags j i) b.d (b.quota i) (b.time i) A k r)
    (f : FamilyBook D (fun j => b.tags j i) b.d ⌊L2 b.d^25⌋₊ A k)
    (hr : 2^r*k = b.ks.get i) (hs : Payment.sep b.w i.val ≤ 4*k)
    (hk : Kernel D₀ univ T rank a)
    (hi : ∀ x ∈ T, ∀ y ∈ T, H.Adj x y → F.Adj x y)
    (hc : ∀ v, (Separation.critical H F T Z rank (Potential.girth b.d) v).card ≤ 2)
    (hu : U.Nonempty) (hb : ∀ x ∈ U, degIn H X x ≤ 10) (j : I)
    (hout : ∀ t ∈ B, ∀ v ∉ U, A t j v = 0)
    (hfull : ∀ v ∈ U, 49/100 * (k:ℝ) ≤ ((degIn H U v + ∑ t ∈ B, A t j v : ℕ):ℝ)) :
    (b.d^Transfer.r0)^12 ≤ (Separation.candidates H U X).card ∨
      (b.d:ℝ)/100 ≤ ∑ t ∈ B, weight b.d (D t).J := by
  rw [← underlying_total m]
  by_cases hw : (b.d:ℝ)/100 ≤ total b.d (B.image Subtype.val)
  · exact Or.inr hw
  push Not at hw
  have hn := total_nonneg b.large B
  obtain ⟨hl,hl'⟩ := separation_cost (b := b) (i := i) hs
  obtain ⟨_,ha,hm,hv⟩ := variance m h f hr hl j
    (show total b.d (B.image Subtype.val) ≤ 2*b.d by linarith only [hn,hw])
  have hd : 10 ≤ (b.d:ℝ) := by
    linarith only [b.transfer.log,Real.log_le_sub_one_of_pos b.large.regular.dpos]
  have hg : (b.d^Transfer.r0)^12 ≤ 2^(Potential.girth b.d/2) :=
    (Prime.large_window b.transfer).trans (Nat.pow_le_pow_right (by decide)
      (Nat.div_le_div_right (Prime.shorter b.large)))
  refine Separation.component hk hi hc (b.prepared.bundle.family.restrict (underlying_sub B))
    hd ?_ hg hl' hu hb (family A k B j) ?_ ?_ ?_
  · rw [← pow_mul]
    exact Nat.le_self_pow (by decide) _
  · have hh := sum_le_sum hfull
    rw [sum_const,nsmul_eq_mul] at hh
    simp only [Nat.cast_add,sum_add_distrib] at hh
    have hz := sum_le_sum_of_subset_of_nonneg (f := fun v => ((∑ t ∈ B, A t j v : ℕ):ℝ))
      (subset_univ U) (fun _ _ _ => Nat.cast_nonneg _)
    rw [Nat.cast_sum]
    linarith only [hh,hz,hm]
  · have hz : (∑ v ∈ U, family A k B j v) = ∑ v, family A k B j v := by
      refine sum_subset (subset_univ _) ?_
      intro v _ hv
      exact sum_eq_zero fun t ht => by simp [density,hout t ht v hv]
    rw [hz]
    linarith only [(abs_le.mp ha).1,hn,mul_le_mul_of_nonneg_right b.scales.iota_bound hn]
  · have hz := pow_le_pow_left₀ b.scales.iota_pos.le b.scales.iota_bound 2
    linarith only [hv,hn,mul_le_mul_of_nonneg_right hz hn]

end LinearArboricity.Channel
