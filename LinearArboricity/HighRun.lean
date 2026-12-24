import LinearArboricity.HighStep

/-! Iteration to the first cost at which the potential excludes witnesses. -/

open Finset SimpleGraph Real
open scoped Classical

namespace LinearArboricity.Channel
open Payment Fragments Scale Splitting Transfer Potential

universe u

variable {V : Type u} [Fintype V] {b : Setup V} {i : b.Time} {s : Position b i.val}
    {A : Finset (Finset V)} {D : b.Tasks i} {k r n y : ℕ}
    {I U : Type u} [Fintype I] [Fintype U]

theorem power_ratio {j k : ℕ} (hj : Stage.Dyadic j) (hk : Stage.Dyadic k) (hle : j ≤ k) :
    ∃ r : ℕ, 2^r*j = k := by
  obtain ⟨a,rfl⟩ := hj
  obtain ⟨b,rfl⟩ := hk
  have ha : a ≤ b := by
    by_contra! h
    exact hle.not_gt (pow_lt_pow_right₀ (by decide : (1:ℕ) < 2) h)
  exact ⟨b-a,by rw [← pow_add,Nat.sub_add_cancel ha]⟩

theorem cost_ratio (b : Setup V) (i : b.Time) :
    ∃ r, 2^r*Splitting.target b.d = b.ks.get i := by
  have hd : Stage.Dyadic (b.ks.get i) := by
    have hh := Pool.schedule_drop b.schedule i.val
    rw [List.drop_eq_getElem_cons i.isLt] at hh
    cases hh with
    | step hk _ => exact hk.power
  apply power_ratio (target_size _).1 hd
  refine le_trans ?_ (Waiting.cost_lower b.schedule i)
  apply (Nat.cast_le (α := ℝ)).mp
  exact (target_size b.d).2.1.trans ((pow_le_pow_left₀ b.large.regular.pos.le
    (four_lower b.large) 2).trans ((pow_le_pow_right₀ b.large.one
      (show 2 ≤ 10 by decide)).trans (Stage.minimum_bound _)))

theorem High.run (h : Course b i s A D n) {p : Board b i s A D n (b.ks.get i) 0 0 I U}
    (a : High p) (hk : Splitting.target b.d ≤ k) (he : 2^r*k = b.ks.get i) :
    ∃ (J : Type u) (_ : Fintype J) (p' : Board b i s A D n k r r J U), High p' := by
  induction r generalizing k with
  | zero =>
    rw [pow_zero,one_mul] at he
    subst k
    exact ⟨I,_,p,a⟩
  | succ r ih =>
    rw [pow_succ,mul_assoc] at he
    obtain ⟨J,inst,p',a'⟩ := ih (by omega) he
    obtain ⟨z,hz⟩ := a'.divide h he hk
    exact ⟨J × Bool,inferInstance,z,hz⟩

end LinearArboricity.Channel
