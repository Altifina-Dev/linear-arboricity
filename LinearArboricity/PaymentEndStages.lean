import LinearArboricity.PaymentOutput
import LinearArboricity.PrimeFinal
import LinearArboricity.PaymentEndParameters
import LinearArboricity.PaymentEnd
import LinearArboricity.Stages

/-! Running the stage induction with both the density and expansion
parameters fixed before choosing the separation cost. -/

open Finset SimpleGraph Real
open scoped Classical

namespace LinearArboricity.Payment.Endgame

open Scale Waiting

universe u

theorem execution (p : Preparations.{u}) : Cycles.RunStages.{u} := by
  intro θ ρ ht ht' hp hp'
  obtain ⟨W₀,d₀,h₀⟩ := eventually_output Prime.splits.{u} ht (by linarith only [ht'])
  obtain ⟨C,W₁,hC,h₁⟩ := p θ ρ ht ht' hp hp'
  obtain ⟨W₂,h₂⟩ := large_scales (10*C) (by linarith only [hC])
  obtain ⟨d₂,h₃⟩ := Sampling.large_eventually ht
  obtain ⟨d₃,h₄⟩ := Transfer.eventually_large power
  let R := exp ((1/(Body.eta ρ θ/8))^4)
  let w := max (max W₀ W₁) (max W₂ (max C R))
  have hw : W₁ ≤ w := le_max_of_le_left (le_max_right _ _)
  obtain ⟨d₁,h₁'⟩ := h₁ w hw
  refine ⟨max (max d₀ d₁) (max d₂ (max d₃ ⌈exp w⌉₊)),8,?_⟩
  intro q d hd hl hx hy he V fV nV G A hg ha B N X hi P H hb hpot U a f ho
    ks r _ hs o L M Z T F hr last Q hlast hQ
  simp only [max_le_iff] at hd
  have hw' : w ≤ log d := by
    have hh := Real.log_le_log (exp_pos w) ((Nat.le_ceil _).trans (Nat.cast_le.mpr hd.2.2.2))
    rwa [Real.log_exp] at hh
  have hh : C ≤ L2 d := by
    have hc : C ≤ w := le_max_of_le_right (le_max_of_le_right (le_max_left _ _))
    exact (hc.trans hw').trans ((le_self_pow₀ hl.sizes.log_degree.le
      (show 5000 ≠ 0 by decide)).trans hl.sizes.log_le)
  let b : Setup V := ⟨G,A,d,q,θ,ρ,B,N,X,H,P,U,a,f,o,ks,r,L,M,Z,T,F,Q,last,w,C,
    he,G,le_rfl,hg,hi,ha,hi,hb,ho,hs,hr,hQ,hlast,h₂ w (le_max_of_le_right (le_max_left _ _)) d hw',
    by linarith only [hC],hh,hl,hx,h₃ d hd.2.1⟩
  have hw₀ : W₀ ≤ w := le_max_of_le_left (le_max_left _ _)
  have hwR : R ≤ w := le_max_of_le_right (le_max_of_le_right (le_max_right _ _))
  have small := Prime.small_iota b (show 0 < Body.eta ρ θ / 8 from
    div_pos (Body.eta_pos hp ht) (by norm_num)) hwR
  have hparams : Parameters b := ⟨ht,ht',hp,hp',hC,hy,h₄ d hd.2.2.1,by
    change 8 * iota b.w ≤ Body.eta ρ θ
    linarith only [small]⟩
  exact h₀ b rfl hw₀ hd.1.1 (main hparams.one hparams.transfer (h₁' b rfl rfl rfl rfl hd.1.2 hparams))

theorem large_degree (p : Preparations.{u}) : RegularEquality.{u} ∧ LargeMaximumDegree.{u} :=
  large_degree_of_stages (execution p)

end LinearArboricity.Payment.Endgame
