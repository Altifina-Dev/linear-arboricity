import LinearArboricity.Stages
import LinearArboricity.PaymentOutput

/-! Reduction to the two splitting arguments of §9. Both thresholds
are independent of the order of the graph. The auxiliary constant
can be fixed before the degree threshold is chosen. -/

open Finset SimpleGraph Real
open scoped Classical

namespace LinearArboricity

universe u

namespace Payment

def MainSplits : Prop :=
  ∀ θ : ℝ, 0 < θ → θ < 1 / 10 →
    ∃ (C W : ℝ), 1 ≤ C ∧ ∀ w ≥ W, ∃ d₀ : ℕ,
    ∀ {V : Type u} [Fintype V] [Nonempty V] (b : Setup V),
      b.θ = θ → b.C = C → b.w = w → d₀ ≤ b.d → Splitting.LargeWalk b.d → MainSplit b

theorem execution (main : MainSplits.{u}) (prime : Prime.Splits.{u}) :
    Cycles.RunStages.{u} := by
  intro θ ρ ht ht' _ _
  obtain ⟨W₀,d₀,h₀⟩ := eventually_output prime ht (by linarith only [ht'])
  obtain ⟨C,W₁,hC,h₁⟩ := main θ ht ht'
  obtain ⟨W₂,h₂⟩ := large_scales (10*C) (by linarith only [hC])
  obtain ⟨d₂,h₃⟩ := Sampling.large_eventually ht
  let w := max (max W₀ W₁) (max W₂ C)
  have hw : W₁ ≤ w := le_max_of_le_left (le_max_right _ _)
  obtain ⟨d₁,h₁'⟩ := h₁ w hw
  refine ⟨max (max d₀ d₁) (max d₂ ⌈exp w⌉₊),8,?_⟩
  intro q d hd hl hx hy he V fV nV G A hg ha B N X hi P H hp _ U a f ho
    ks r _ hs o L M Z R F hr last Q hlast hQ
  simp only [max_le_iff] at hd
  have hw' : w ≤ log d := by
    have hh := Real.log_le_log (exp_pos w) ((Nat.le_ceil _).trans (Nat.cast_le.mpr hd.2.2))
    rwa [Real.log_exp] at hh
  have hh : C ≤ Scale.L2 d := by
    have hc : C ≤ w := le_max_of_le_right (le_max_right _ _)
    exact (hc.trans hw').trans ((le_self_pow₀ hl.sizes.log_degree.le
      (show 5000 ≠ 0 by decide)).trans hl.sizes.log_le)
  let b : Setup V := ⟨G,A,d,q,θ,ρ,B,N,X,H,P,U,a,f,o,ks,r,L,M,Z,R,F,Q,last,w,C,
    he,G,le_rfl,hg,hi,ha,hi,hp,ho,hs,hr,hQ,hlast,h₂ w (le_max_of_le_right (le_max_left _ _)) d hw',
    hC,hh,hl,hx,h₃ d hd.2.1⟩
  have hw₀ : W₀ ≤ w := le_max_of_le_left (le_max_left _ _)
  exact h₀ b rfl hw₀ hd.1.1 (h₁' b rfl rfl rfl hd.1.2 hy)

end Payment

theorem large_degree_of_splits (main : Payment.MainSplits.{u}) (prime : Payment.Prime.Splits.{u}) :
    RegularEquality.{u} ∧ LargeMaximumDegree.{u} :=
  large_degree_of_stages (Payment.execution main prime)

end LinearArboricity
