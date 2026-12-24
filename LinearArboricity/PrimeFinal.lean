import LinearArboricity.PrimeThree

/-!
The primed splitting theorem. Choose the separation power first,
then an absolute upper bound on the blocked fraction. The old
protection scale can be arbitrarily large relative to the new one.
-/

open Finset SimpleGraph Real
open scoped Classical

namespace LinearArboricity.Payment.Prime

open Splitting Potential Scale Terminal

universe u

lemma separator_exists : ∃ z l : ℕ, z = 8*(2^l*2) ∧ 100 ≤ 2^l*2 ∧
    20000 ≤ log z ∧ 1 ≤ (z:ℝ) ∧ ∃ t : ℕ, z = 2^t := by
  obtain ⟨l,hl⟩ := pow_unbounded_of_one_lt (exp 20000) (by norm_num : (1:ℝ) < 2)
  let z : ℕ := 8*(2^l*2)
  have he : exp 20000 ≤ (z:ℝ) := by
    unfold z
    push_cast
    linarith only [hl,exp_pos 20000]
  have ht : (100:ℝ) ≤ (↑(2^l*2 : ℕ):ℝ) := by
    push_cast
    linarith only [hl,Real.add_one_le_exp 20000]
  exact ⟨z,l,rfl,by exact_mod_cast ht,(Real.le_log_iff_exp_le ((exp_pos _).trans_le he)).mpr he,
    by linarith only [he,Real.add_one_le_exp 20000],3+(l+1),
    by rw [pow_add,pow_succ (2:ℕ) l]; rfl⟩

theorem splits : Splits.{u} := by
  obtain ⟨z,l,hz,hn,hl,hz',hz''⟩ := separator_exists
  obtain ⟨d₀,hd₀⟩ := Transfer.eventually_large 6
  obtain ⟨d₁,hd₁⟩ := Transfer.eventually_large (Transfer.r0*12+1)
  obtain ⟨d₂,hd₂⟩ := Pool.eventually_large
  obtain ⟨d₃,hd₃⟩ := Scale.eventually_growth (40*(20*Transfer.r0+1000))
  obtain ⟨d₄,hd₄⟩ := exists_nat_gt (exp (100000*(z:ℝ)))
  have hzpos : 0 < (z:ℝ) := zero_lt_one.trans_le hz'
  refine ⟨max d₀ (max d₁ (max d₂ (max d₃ d₄))),1/(4096*z),1,by positivity,le_rfl,?_⟩
  intro V _ I _ d p k G H L M X A a μ N η hD he h
  have hp := hd₁ p (by omega)
  have hd := hd₀ d ((by omega : d₀ ≤ p).trans h.scale)
  have ht : 100000*(z:ℝ) ≤ log p := (Real.le_log_iff_exp_le hp.cover.pos).mpr
    (hd₄.le.trans (Nat.cast_le.mpr (by omega)))
  obtain ⟨J,inst,F,E,T,U,W,s,hc,b,hf,hs⟩ := h.prepare (hd₂ p (by omega)) hp (hd₃ p (by omega))
    (by unfold Transfer.r0; decide) hd hz' hz'' ht he
  exact b.three h hd hp le_rfl hz hn hl hc hf hs

end LinearArboricity.Payment.Prime
