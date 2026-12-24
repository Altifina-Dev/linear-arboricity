import LinearArboricity.SharpHigh

/-! No transfer is needed between the cycle threshold and the
separation threshold. The test on the old blocked set still runs. -/

open Finset SimpleGraph Real
open scoped Classical

namespace LinearArboricity.Channel
open Payment Fragments Scale Splitting Transfer Potential

universe u

variable {V : Type u} [Fintype V] {b : Setup V} {i : b.Time} {s : Position b i.val}
    {A : Finset (Finset V)} {D : b.Tasks i} {k r n y : ℕ}
    {I U : Type u} [Fintype I] [Fintype U]

open Separation

theorem Sharp.static {p : Board b i s A D n (2*k) r y I U} (b₀ : Sharp p)
    (h : Course b i s A D n) (hk : 0 < k) (he : 2^r*(2*k) = b.ks.get i)
    {C : Type u} [Fintype C] (c : I → V → V → C) :
    ∃ p' : Board b i s A D n k (r+1) y (I × Bool) U,
      Sharp p' ∧ p'.X = p.X ∧ p'.o = p.o ∘ Prod.fst ∧
        ∀ j a, Allocated (p.T j) ∅ ∅ (p.o j) (c j) (1/2) (p'.T (j,a)) a k := by
  have hu := s.subjects h.matches_task
  obtain ⟨hr,hw,_⟩ := p.data.ready h.source hu (stages_depth he (by omega)).2.2.2
  have hc := p.data.tests.book.cost
  rw [Nat.cast_mul,Nat.cast_ofNat] at hr hw hc
  have hf (j : I) : Flow ∅ ∅ (p.o j) (1/2) (fun _ => 1/2) := by
    refine ⟨by norm_num,by simp,fun x a => ⟨0,by norm_num,?_⟩⟩
    simp [occupied,Balance.fiber]
  obtain ⟨Y,w,ht,hy,hz⟩ := choose hu hk hc p.X hr hw h.range (fun j => empty_subset (p.T j))
    p.data.fits hf (by simp) c
  have hd (j : I) : Balance.Divide (p.T j) (fun a => Y (j,a)) := by
    simpa using (hz j).1
  have ha (j : I × Bool) : Y j ⊆ p.T j.1 := fun e he => ((hd j.1 e j.2).mp he).1
  have hh := b₀.data.child h.source hu ht hy (Subset.refl _) (by
    intro j a
    have hh := b.transfer.pos
    have hh' := (hu.sites j).expander.lower b.large.regular
    have hp := b.large.regular.pos
    have hq := (div_nonneg b.large.regular.dpos.le (pow_nonneg hp.le 24)).trans hh'
    rw [Finset.sdiff_self,sum_empty]
    positivity)
  refine ⟨⟨p.L,p.N,p.X,Y,p.o ∘ Prod.fst,p.labels.branch w,p.exposed.static hd,loosen hh,
    fun j => (p.directed j.1).sub (ha j),fun j => (ha j).trans (p.real j.1),p.left,p.right⟩,
    hh.tests.blocked,rfl,rfl,fun j a => ?_⟩
  obtain ⟨_,_,hb⟩ := (hz j).2
  exact (hb a).2

variable {F : I → SimpleGraph V} {m : ℕ}

theorem Sharp.halve (h : Course b i s A D n) {p : Board b i s A D n (2*k) r y I U}
    (b₀ : Sharp p) (a : Middle p F (2*m)) (hk : 0 < k) (he : 2^r*(2*k) = b.ks.get i) :
    ∃ p' : Board b i s A D n k (r+1) y (I × Bool) U, Sharp p' ∧ Middle p' (F ∘ Prod.fst) m := by
  let c := fun j => flag (F j) b.S p.X b.rank (girth b.d)
  obtain ⟨p',hz,hx,ho,ha⟩ := b₀.static h hk he c
  refine ⟨p',hz,⟨?_,?_⟩⟩
  · rintro ⟨j,u⟩ x ht v hv hab
    exact a.inside j x ht v hv ⟨hab.1,(mem_sdiff.mp ((ha j u).subset hab.2)).1⟩
  · rintro ⟨j,u⟩ x t
    rw [ho,hx]
    have hu := (abs_lt.mp ((ha j u).other x t ⟨true⟩)).2
    rw [show Potential.share (1/2) u = 1/2 by cases u <;> norm_num [Potential.share,Sampling.coin]] at hu
    have hc : ((category (p.T j) ∅ (p.o j) (c j) x t ⟨true⟩).card:ℝ) ≤ 2*m := by
      exact_mod_cast a.bins j x t
    have hh : ((category (p'.T (j,u)) ∅ (p.o j) (c j) x t ⟨true⟩).card:ℝ) < (m:ℝ)+1 :=
      by linarith only [hu,hc]
    exact Nat.le_of_lt_succ (by exact_mod_cast hh :
      (category (p'.T (j,u)) ∅ (p.o j) (c j) x t ⟨true⟩).card < m+1)

theorem Sharp.middle_run (h : Course b i s A D n) {l : ℕ} {p : Board b i s A D n k r y I U}
    {F : I → SimpleGraph V} (b₀ : Sharp p) (a : Middle p F (2^l)) (he : 2^r*k = b.ks.get i)
    (hk : k = 2^l * Payment.sep b.w i.val) :
    ∃ (J : Type u) (_ : Fintype J)
      (p' : Board b i s A D n (Payment.sep b.w i.val) (r+l) y J U) (F' : J → SimpleGraph V), Sharp p' ∧ Middle p' F' 1 := by
  induction l generalizing k r I with
  | zero =>
    rw [pow_zero,one_mul] at hk
    subst k
    exact ⟨I,_,p,F,b₀,a⟩
  | succ l ih =>
    let m := 2^l * Payment.sep b.w i.val
    rw [pow_succ',mul_assoc] at hk
    subst k
    rw [pow_succ'] at a
    have hm : 0 < m := Nat.mul_pos (pow_pos (by decide) _) (Payment.dyadic _ _).pos
    obtain ⟨p',hz,a'⟩ := b₀.halve h a hm he
    have hg : 2^(r+1)*m = b.ks.get i := by rw [pow_succ,mul_assoc]; exact he
    rw [show r+l.succ = r+1+l by omega]
    exact ih hz a' hg rfl

theorem Sharp.reach (h : Course b i s A D n)
    {p : Board b i s A D n (b.ks.get i) 0 0 I U} (b₀ : Sharp p) (a : High p) :
    ∃ (r y : ℕ) (J : Type u) (_ : Fintype J)
      (p' : Board b i s A D n (Payment.sep b.w i.val) r y J U) (F' : J → SimpleGraph V),
      Sharp p' ∧ Middle p' F' 1 ∧ 2^r*Payment.sep b.w i.val = b.ks.get i ∧ y ≤ r := by
  obtain ⟨u,hu⟩ := cost_ratio b i
  have ht := target_size b.d
  have hh : Payment.sep b.w i.val ≤ Splitting.target b.d := by
    apply (Nat.cast_le (α := ℝ)).mp
    exact (sep_small b i).trans ((le_self_pow₀ b.large.sizes.log_degree.le
      (show 2 ≠ 0 by decide)).trans (cycle_cost b).2.2)
  obtain ⟨v,hv⟩ := power_ratio (Payment.dyadic _ _) ht.1 hh
  obtain ⟨J,inst,z,h',hz⟩ := b₀.run h a le_rfl hu
  obtain ⟨F,hF⟩ := hz.middle hu hv
  obtain ⟨J',inst',p',F',hh',hm⟩ := h'.middle_run h hF hu hv.symm
  exact ⟨u+v,u,J',inst',p',F',hh',hm,by rw [pow_add,mul_assoc,hv,hu],by omega⟩

end LinearArboricity.Channel
