import LinearArboricity.RoundBoard
import LinearArboricity.PrimeFlatHalve

/-! Choose signs satisfying the family tests in addition to the four
individual tests when the branch law and vertex bounds are already known. -/

open Finset SimpleGraph Real
open scoped Classical

namespace LinearArboricity.Fragments
open TagTest Body Scale Payment

universe u

variable {W V J I : Type u} [Fintype W] [Fintype V] [Fintype J] [Fintype I]
    {E : Type*} {T : J → I → V → Finset E} {name : E → W} {cap : J → ℝ}
    {d K : ℕ} {D : J → Task V K} {q t k N : ℝ}

open LocalLemma Sampling

theorem Law.flat_choose (hl : Law T name k K (fun _ => 12) (8*↑(d^3)))
    (ha : Limited T name 12)
    (hz : Subjects D d q t)
    (bit : E → Bool) (X : Finset V) (hr : Room T D k)
    (hw : ∀ i j, ∑ v, ((T j i v).card : ℝ) ≤ 4*k*Body.weight d (D j).J)
    {n : ℕ} (hn : (n : ℝ) ≤ L2 d^25) :
    ∃ x, LevelTests D d q t k X T name bit x ∧
      Families T name bit (fun j => Body.weight d (D j).J) k 12 n x := by
  have hd := hz.large
  have hp := hd.regular.pos
  have hi : 8*(↑(d^3):ℝ) ≤ width (L4 d) := by
    refine le_trans ?_ (width_power hd (m := 4) ?_)
    · rw [Nat.cast_pow,pow_succ' (d:ℝ) 3]
      exact mul_le_mul_of_nonneg_right
        ((by norm_num : (8:ℝ) ≤ 100).trans (scale_range hd).large |>.trans
          (scale_range hd).high) (by positivity)
    · exact (by norm_num : ((4:ℕ):ℝ) ≤ 16).trans (hd.regular.scale.trans
        (le_self_pow₀ hd.regular.one (by decide)))
  have z := hl.regime hz (fun _ => twelve hd) (by positivity) hi
  have he (j) : d ≤ Body.weight d (D j).J * L4 d := by
    have hu := (div_le_iff₀ (pow_pos hp _)).mp ((hz.sites j).expander.lower hd.regular)
    have hw' := (div_nonneg hd.regular.dpos.le (pow_nonneg hp.le 24)).trans
      ((hz.sites j).expander.lower hd.regular)
    exact hu.trans (mul_le_mul_of_nonneg_left ((pow_le_pow_right₀ hd.regular.one
      (by decide : 24 ≤ 5000)).trans hd.separate) hw')
  have hf := hl.allFamilies bit hd z (fun j => (hz.sites j).size) hz.overlap
    (hl.fits hz).1 hn ha (by norm_num) (fun _ => le_rfl) hr.tags hw he
  obtain ⟨x,hx,hs,_⟩ := hl.joint hz X bit (fun _ => twelve hd) z hr.tags hf no_extra
    (by unfold allowance; positivity) (by simp)
  exact ⟨x,hx,hs⟩

end LinearArboricity.Fragments
