import LinearArboricity.WaitingLinkScale

/-! The link local lemma at the numerical scales of Section 9.3. -/

open Real

namespace LinearArboricity.Terminal.Links
open Scale Transfer

variable {b K M D N d i j : ℕ}

lemma threshold (hd : Transfer.Large K d) :
    2 ≤ hubThreshold d ∧ 0 ≤ 2/hubThreshold d ∧ 64*(2/hubThreshold d) ≤ (1/16)^4 := by
  have hh := hubThreshold_le hd
  have h : 0 < hubThreshold d := by linarith only [hh]
  refine ⟨by linarith only [hh],by positivity,?_⟩
  rw [← mul_div_assoc,div_le_iff₀ h]
  linarith only [hh]

lemma length_estimates (hd : Transfer.Large K d) (hi : 1 ≤ i) :
    2*⌈(log d)^3⌉₊ ≤ blockSize d i ∧ 1000*log d ≤ blockSize d i ∧ 1000 ≤ blockSize d i := by
  have h := hd.growth.log_degree.le
  have hh := (log_cube hd).trans (blockSize_low hd hi)
  have he : log d ≤ (log d)^3 := by simpa using pow_le_pow_right₀ h (by decide : 1 ≤ 3)
  have hl : 1000*log d ≤ blockSize d i := by linarith only [hh,he]
  have hu : (1000:ℝ) ≤ blockSize d i := by linarith only [hl,h]
  have hv : (2:ℝ)*⌈(log d)^3⌉₊ ≤ blockSize d i := by
    linarith only [hh,he,h,Nat.ceil_lt_add_one (pow_nonneg hd.pos.le 3)]
  exact ⟨by exact_mod_cast hv,hl,by exact_mod_cast hu⟩

lemma budget (hd : Transfer.Large K d) (hM : M ≤ d^K) (hD : D ≤ d^K)
    (hN : N+1 ≤ d^K) (hn : d ≤ N) :
    Budget d (blockSize d 100) M (blockSize d 100 ^ 2) N D (hubThreshold d) := by
  let b := blockSize d 100
  obtain ⟨hl,hh,ht⟩ := length_estimates hd (by decide : 1 ≤ 100)
  have he : b ≤ d := blockSize_degree hd (by decide)
  have hr : 10*b ≤ b^2 := by rw [sq]; exact Nat.mul_le_mul_right _ (le_trans (by decide) ht)
  have hb : 2*b ≤ d^3 := by
    refine le_trans ?_ (Nat.pow_le_pow_right (by omega : 0 < d) (by decide : 2 ≤ 3))
    rw [sq]
    exact Nat.mul_le_mul (by omega) he
  have hg : 100 * (↑(10*b : ℕ) : ℝ) * log d ≤ (↑(b^2 : ℕ) : ℝ) := by
    push_cast
    change 1000*log d ≤ (b:ℝ) at hh
    linarith only [mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg (α := ℝ) b)]
  obtain ⟨h1,h2,h3⟩ := threshold hd
  have hx : (32:ℝ) ≤ (d:ℝ)^K := by exact_mod_cast (show 32 ≤ d^K by omega)
  have he' : b ≤ d^K := by omega
  refine ⟨le_trans (show 2 ≤ 10*b by omega) hr,hr,hb,by omega,he.trans hn,
    hd.growth.log_degree.le,hg,h1,h3.trans (by norm_num),?_⟩
  refine le_trans ?_ (discount hd hl)
  exact account h2 h3 hx (by exact_mod_cast hN) (by exact_mod_cast hD)
    (by exact_mod_cast hM) (by exact_mod_cast he')

lemma cost_polynomial (hd : Transfer.Large K d) (hk : r0*12+6 ≤ K) :
    (2*(blockSize d 100)^2+6*d^3+1)*(2*d^(r0*12))+1 ≤ d^K := by
  have he := blockSize_degree hd (by decide : 100 ≤ 1000)
  have ht := hd.cover.degree
  have hp : 0 < d := by omega
  have h1 : 0 < d^3 := pow_pos hp _
  have h2 := (Nat.pow_le_pow_left he 2).trans (Nat.pow_le_pow_right hp (by decide : 2 ≤ 3))
  have h3 : 2*blockSize d 100^2+6*d^3+1 ≤ d^4 := by
    rw [pow_succ d 3]
    have := Nat.mul_le_mul_left (d^3) ht
    omega
  have h4 : 2*d^(r0*12) ≤ d^(r0*12+1) := by rw [pow_succ']; exact Nat.mul_le_mul_right _ (by omega)
  have h5 := Nat.mul_le_mul h3 h4
  rw [← pow_add] at h5
  refine le_trans ?_ (Nat.pow_le_pow_right hp hk)
  rw [show r0*12+6 = 4+(r0*12+1)+1 by omega,pow_succ d (4+(r0*12+1))]
  have hh := Nat.mul_le_mul_left (d^(4+(r0*12+1))) ht
  have : 0 < d^(4+(r0*12+1)) := pow_pos hp _
  omega

end LinearArboricity.Terminal.Links
