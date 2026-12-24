import LinearArboricity.FullLineHigh
import LinearArboricity.SharpMiddle

/-! A class is split into two directional bins. Below the cycle
threshold both bins halve with ceiling, so each ends with at most
one socket. -/

open Finset SimpleGraph Real
open scoped Classical

namespace LinearArboricity.Sockets.Line
open Channel
open Payment Fragments Scale Splitting Transfer Potential

universe u

variable {V : Type u} [Fintype V] {b : Setup V} {i : b.Time} {s : Position b i.val}
    {A : Finset (Finset V)} {D : b.Tasks i} {k r n y : ℕ}
    {I U : Type u} [Fintype I] [Fintype U]

variable {σ : Spec V} {u₀ : Dir V} {S : Bag V} {R : I → Bag V} {δ : ℝ}

open Separation

structure Narrow (σ : Spec V) (w : Dir V) (S : Bag V) (R : I → Bag V)
    (p : Board b i s A D n k r y I U) (m : ℕ) : Prop extends Carried σ w S R p where
  rows : ∀ j v a, (atRow σ (R j) w v a).card ≤ m
  cols : ∀ j c a, (atCol σ (R j) w c a).card ≤ m

omit [Fintype V] in
theorem narrow_half {R : Bag V} {z : Dir V} {m : ℕ}
    (h : Balance.Fair R (fun _ => 1/2) z) (hc : R.card ≤ 2*m) (j : Bool) :
    (Balance.piece R z j).card ≤ m := by
  apply h.capacity
  rw [Balance.target_const (α := 1/2) (fun _ _ => rfl),
    show Potential.share (1/2) j = 1/2 by cases j <;> norm_num [Potential.share,Sampling.coin]]
  have ha : (R.card:ℝ) ≤ 2*m := by exact_mod_cast hc
  linarith only [ha]

theorem Narrow.static {p : Board b i s A D n (2*k) r y I U} {m : ℕ}
    (sock : Narrow σ u₀ S R p (2*m)) (b₀ : Sharp p)
    (h : Course b i s A D n) (hk : 0 < k) (he : 2^r*(2*k) = b.ks.get i)
    {C : Type u} [Fintype C] (c : I → V → V → C) :
    ∃ p' : Board b i s A D n k (r+1) y (I × Bool) U,
      ∃ R', Narrow σ u₀ S R' p' m ∧ Sharp p' ∧ p'.X = p.X ∧ p'.o = p.o ∘ Prod.fst ∧
        ∀ j a, Allocated (p.T j) ∅ ∅ (p.o j) (c j) (1/2) (p'.T (j,a)) a k := by
  have hu := s.subjects h.matches_task
  obtain ⟨hr,hw,_⟩ := p.data.ready h.source hu (stages_depth he (by omega)).2.2.2
  have hc := p.data.tests.book.cost
  rw [Nat.cast_mul,Nat.cast_ofNat] at hr hw hc
  have hf (j : I) : Flow ∅ ∅ (p.o j) (1/2) (fun _ => 1/2) := by
    refine ⟨by norm_num,by simp,fun x a => ⟨0,by norm_num,?_⟩⟩
    simp [occupied,Balance.fiber]
  obtain ⟨Y,w,z,hz₀,hsafe,ht,hy,hz⟩ := Line.choose hu hk hc p.X hr hw h.range (fun j => empty_subset (p.T j))
    sock.safe hf (by simp) c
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
    children R z,
    ⟨⟨sock.distribution.map (Y := fun j => Balance.piece (R j) (z j))
      (fun j => distribute _ _),hsafe⟩,?_,?_⟩,hh.tests.blocked,rfl,rfl,fun j a => ?_⟩
  · rintro ⟨j,t⟩ v a
    rw [children,atRow_piece]
    exact narrow_half ((hz₀ j).site v a) (sock.rows j v a) t
  · rintro ⟨j,t⟩ x a
    rw [children,atCol_piece]
    exact narrow_half ((hz₀ j).cls x a) (sock.cols j x a) t
  obtain ⟨_,_,hb⟩ := (hz j).2
  exact (hb a).2


end LinearArboricity.Sockets.Line
