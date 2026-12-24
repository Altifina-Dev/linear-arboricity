import LinearArboricity.CourseLimits

/-! Simultaneous directed signs without any further transfers. -/

open Finset SimpleGraph Real
open scoped Classical

namespace LinearArboricity.Channel
open Payment Fragments Scale Splitting Transfer Potential

universe u

variable {V : Type u} [Fintype V] {b : Setup V} {i : b.Time} {s : Position b i.val}
    {A : Finset (Finset V)} {D : b.Tasks i} {k r n y : ℕ}
    {I U : Type u} [Fintype I] [Fintype U]

theorem Board.halve (p : Board b i s A D n (2*k) r y I U)
    (h : Course b i s A D n) (hk : 0 < k) (he : 2^r*(2*k) = b.ks.get i)
    {C : Type u} [Fintype C] (c : I → V → V → C) :
    ∃ p' : Board b i s A D n k (r+1) y (I × Bool) U,
      p'.X = p.X ∧ p'.o = p.o ∘ Prod.fst ∧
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
  have hh := p.data.child h.source hu ht hy (Subset.refl _) (by
    intro j a
    have hh := b.transfer.pos
    have hh' := (hu.sites j).expander.lower b.large.regular
    have hp := b.large.regular.pos
    have hq := (div_nonneg b.large.regular.dpos.le (pow_nonneg hp.le 24)).trans hh'
    rw [Finset.sdiff_self,sum_empty]
    positivity)
  refine ⟨⟨p.L,p.N,p.X,Y,p.o ∘ Prod.fst,p.labels.branch w,p.exposed.static hd,hh,
    fun j => (p.directed j.1).sub (ha j),fun j => (ha j).trans (p.real j.1),p.left,p.right⟩,
    rfl,rfl,fun j a => ?_⟩
  obtain ⟨_,_,hb⟩ := (hz j).2
  exact (hb a).2

end LinearArboricity.Channel
