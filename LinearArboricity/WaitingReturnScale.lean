import LinearArboricity.WaitingLinkAndCut
import LinearArboricity.WaitingFreeTerminal

/-! Bound both kinds of return by the same geometric tail. -/

open Real

namespace LinearArboricity.Terminal.Links
open Scale Transfer

variable {b K M D N d : ℕ} {u δ : ℝ}

lemma returns_long (h : 0 ≤ δ) (h' : 64*δ ≤ (1/16)^4) (b : ℕ) :
    (4:ℝ)^b * δ^(2*b) ≤ (1/2)^b := by
  rw [pow_mul,← mul_pow]
  exact pow_le_pow_left₀ (by positivity) (show 4*δ^2 ≤ 1/2 by nlinarith only [h,h']) _

lemma returns_short (h : 0 ≤ δ) (h' : 64*δ ≤ (1/16)^4) (b : ℕ) :
    (4:ℝ)^b * (2^b*(64*δ)^((b+3)/4)) ≤ (1/2)^b := by
  have he : (64*δ)^((b+3)/4) ≤ (1/16)^b := by
    refine le_trans (pow_le_pow_left₀ (by positivity) h' _) ?_
    rw [← pow_mul]
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he
    (by positivity)) (by positivity)).trans ?_
  rw [← mul_pow,← mul_pow]
  norm_num

lemma polynomial (hu : 32 ≤ u) (hN : (N:ℝ)+1 ≤ u) (hD : (D:ℝ) ≤ u)
    (hM : (M:ℝ) ≤ u) (hb : (b:ℝ) ≤ u) :
    (1+(N:ℝ)) * (2*(N*((N+1)*(D:ℝ)))*(M*2*b*(2*b)+1) + D*(M*2*b)+1) ≤ u^8 := by
  have hp : 0 ≤ u := by linarith only [hu]
  have h1 : 1 ≤ u := by linarith only [hu]
  have hN' : (N:ℝ) ≤ u := by linarith only [hN]
  have he : 1+(N:ℝ) ≤ u := by rwa [add_comm]
  have hh : (1+(N:ℝ)) * (2*(N*((N+1)*(D:ℝ)))*(M*2*b*(2*b)+1) + D*(M*2*b)+1) ≤
      u * (2*(u*(u*u))*(u*2*u*(2*u)+1) + u*(u*2*u)+1) := by
    gcongr
  refine hh.trans ?_
  have h4 := pow_le_pow_right₀ h1 (show 4 ≤ 7 by decide)
  have h7 := pow_le_pow_right₀ h1 (show 1 ≤ 7 by decide)
  have h8 := mul_le_mul_of_nonneg_right hu (pow_nonneg hp 7)
  linarith only [h4,h7,h8,pow_nonneg hp 7]

lemma account (h : 0 ≤ δ) (h' : 64*δ ≤ (1/16)^4)
    (hu : 32 ≤ u) (hN : (N:ℝ)+1 ≤ u) (hD : (D:ℝ) ≤ u)
    (hM : (M:ℝ) ≤ u) (hb : (b:ℝ) ≤ u) :
    let Z := M*2*b*4^b
    (1+(N:ℝ)) *
      (2*(N*((N+1)*(D:ℝ)))*↑(Z*(2*b)+1 : ℕ)*δ^(2*b) +
        (↑(D*Z:ℕ)+1:ℝ)*(2^b*(64*δ)^((b+3)/4))) ≤ u^8 * (1/2)^b := by
  dsimp only
  push_cast
  let α : ℝ := 2*(N*((N+1)*(D:ℝ)))
  let β := (2:ℝ)^b*(64*δ)^((b+3)/4)
  have hu' := polynomial hu hN hD hM hb
  have hc : (1:ℝ) ≤ 4^b := one_le_pow₀ (by norm_num)
  have ha : 0 ≤ α := by unfold α; positivity
  have hβ : 0 ≤ β := by unfold β; positivity
  calc
    _ ≤ (1+(N:ℝ)) *
        (α*(M*2*b*4^b*(2*b)+4^b)*δ^(2*b) + (D*(M*2*b*4^b)+4^b)*β) := by
      unfold α β
      gcongr
    _ = (1+(N:ℝ)) *
        (α*(M*2*b*(2*b)+1)*(4^b*δ^(2*b)) + (D*(M*2*b)+1)*(4^b*β)) := by ring
    _ ≤ (1+(N:ℝ)) * (α*(M*2*b*(2*b)+1)*(1/2)^b + (D*(M*2*b)+1)*(1/2)^b) := by
      have hh := returns_long h h' b
      have hh' : 4^b*β ≤ (1/2)^b := returns_short h h' b
      gcongr
    _ = (1+(N:ℝ)) * (α*(M*2*b*(2*b)+1) + D*(M*2*b)+1) * (1/2)^b := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hu' (by positivity)

lemma discount (hd : Transfer.Large K d) (hb : 2*⌈(log d)^3⌉₊ ≤ b) :
    ((d:ℝ)^K)^8 * (1/2)^b ≤ 1/4 := by
  have he := Free.discount (B := 4*K) hd le_rfl (Free.decay (Nat.le_ceil _))
  have hs : (1/2:ℝ)^b ≤ (1/2)^(2*⌈(log d)^3⌉₊) :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hb
  refine (mul_le_mul_of_nonneg_left hs (by positivity)).trans ?_
  rw [← pow_mul,show K*8 = (4*K)*2 by omega,mul_comm 2,pow_mul _ _ 2,pow_mul (1/2:ℝ) _ 2,← mul_pow]
  exact (pow_le_pow_left₀ (by positivity) he 2).trans (by norm_num)

end LinearArboricity.Terminal.Links
