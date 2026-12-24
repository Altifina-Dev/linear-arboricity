import LinearArboricity.Middle

/-! A real edge in a descendant keeps its status at both ends.
At separation cost each vertex has at most two critical incidences. -/

open Finset SimpleGraph Real
open scoped Classical

namespace LinearArboricity.Channel
open Payment Fragments Scale Splitting Transfer Potential

universe u

variable {V : Type u} [Fintype V] {b : Setup V} {i : b.Time} {s : Position b i.val}
    {A : Finset (Finset V)} {D : b.Tasks i} {k r n y : ℕ}
    {I U : Type u} [Fintype I] [Fintype U]

open Separation

theorem Middle.two {p : Board b i s A D n k r y I U}
    {F : I → SimpleGraph V} (a : Middle p F 1) (j : I) (x : V) :
    (critical (portion b.H (p.T j)) (F j) b.S p.X b.rank (girth b.d) x).card ≤ 2 := by
  have ha := a.bins j x false
  have hb := a.bins j x true
  rw [flag_card (p.real j) (p.directed j)] at ha hb
  have he := add_le_add ha hb
  rw [Balance.piece_count] at he
  exact he

theorem Middle.run (h : Course b i s A D n) {l : ℕ} {p : Board b i s A D n k r y I U}
    {F : I → SimpleGraph V} (a : Middle p F (2^l)) (he : 2^r*k = b.ks.get i)
    (hk : k = 2^l * Payment.sep b.w i.val) :
    ∃ (J : Type u) (_ : Fintype J)
      (p' : Board b i s A D n (Payment.sep b.w i.val) (r+l) y J U) (F' : J → SimpleGraph V), Middle p' F' 1 := by
  induction l generalizing k r I with
  | zero =>
    rw [pow_zero,one_mul] at hk
    subst k
    exact ⟨I,_,p,F,a⟩
  | succ l ih =>
    let m := 2^l * Payment.sep b.w i.val
    rw [pow_succ',mul_assoc] at hk
    subst k
    rw [pow_succ'] at a
    have hm : 0 < m := Nat.mul_pos (pow_pos (by decide) _) (Payment.dyadic _ _).pos
    obtain ⟨p',a'⟩ := a.halve h hm he
    have hg : 2^(r+1)*m = b.ks.get i := by rw [pow_succ,mul_assoc]; exact he
    rw [show r+l.succ = r+1+l by omega]
    exact ih a' hg rfl

theorem reach_middle (h : Course b i s A D n)
    {p : Board b i s A D n (b.ks.get i) 0 0 I U} (a : High p) :
    ∃ (r y : ℕ) (J : Type u) (_ : Fintype J)
      (p' : Board b i s A D n (Payment.sep b.w i.val) r y J U) (F' : J → SimpleGraph V),
      Middle p' F' 1 ∧ 2^r*Payment.sep b.w i.val = b.ks.get i ∧ y ≤ r := by
  obtain ⟨u,hu⟩ := cost_ratio b i
  have ht := target_size b.d
  have hh : Payment.sep b.w i.val ≤ Splitting.target b.d := by
    apply (Nat.cast_le (α := ℝ)).mp
    exact (sep_small b i).trans ((le_self_pow₀ b.large.sizes.log_degree.le
      (show 2 ≠ 0 by decide)).trans (cycle_cost b).2.2)
  obtain ⟨v,hv⟩ := power_ratio (Payment.dyadic _ _) ht.1 hh
  obtain ⟨J,inst,z,hz⟩ := a.run h le_rfl hu
  obtain ⟨F,hF⟩ := hz.middle hu hv
  obtain ⟨J',inst',p',F',hm⟩ := hF.run h hu hv.symm
  exact ⟨u+v,u,J',inst',p',F',hm,by rw [pow_add,mul_assoc,hv,hu],by omega⟩

end LinearArboricity.Channel
