import LinearArboricity.FlagBin
import LinearArboricity.BoardHalve

/-! Crossing from the cycle threshold to the separation threshold. -/

open Finset SimpleGraph Real
open scoped Classical

namespace LinearArboricity.Channel
open Payment Fragments Scale Splitting Transfer Potential

universe u

variable {V : Type u} [Fintype V] {b : Setup V} {i : b.Time} {s : Position b i.val}
    {A : Finset (Finset V)} {D : b.Tasks i} {k r n y : ℕ}
    {I U : Type u} [Fintype I] [Fintype U]

open Separation

structure Middle (p : Board b i s A D n k r y I U) (F : I → SimpleGraph V) (m : ℕ) :
    Prop where
  inside : ∀ j, ∀ x ∈ b.S, ∀ v ∈ b.S, (portion b.H (p.T j)).Adj x v → (F j).Adj x v
  bins : ∀ j x a, (category (p.T j) ∅ (p.o j) (flag (F j) b.S p.X b.rank
    (girth b.d)) x a ⟨true⟩).card ≤ m

theorem High.middle {p : Board b i s A D n (Splitting.target b.d) r r I U}
    (a : High p) (he : 2^r*Splitting.target b.d = b.ks.get i) {m : ℕ}
    (hm : m * Payment.sep b.w i.val = Splitting.target b.d) :
    ∃ F, Middle p F m := by
  refine ⟨fun j => portion b.H (p.T j ∩ kernelSet b.H b.S),?_,?_⟩
  · intro j x hx v hv ha
    exact ⟨ha.1,mem_inter.mpr ⟨ha.2,mem_kernelSet.mpr ⟨ha.1,hx,hv⟩⟩⟩
  · intro j x c
    rw [flag_card (p.real j) (p.directed j)]
    apply le_trans (card_le_card (filter_subset _ _))
    exact Nat.le_of_mul_le_mul_right ((a.critical he j x).trans hm.ge)
      (Payment.dyadic _ _).pos

variable {F : I → SimpleGraph V} {m : ℕ}

theorem Middle.halve (h : Course b i s A D n) {p : Board b i s A D n (2*k) r y I U}
    (a : Middle p F (2*m)) (hk : 0 < k) (he : 2^r*(2*k) = b.ks.get i) :
    ∃ p' : Board b i s A D n k (r+1) y (I × Bool) U, Middle p' (F ∘ Prod.fst) m := by
  let c := fun j => flag (F j) b.S p.X b.rank (girth b.d)
  obtain ⟨p',hx,ho,ha⟩ := p.halve h hk he c
  refine ⟨p',⟨?_,?_⟩⟩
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

end LinearArboricity.Channel
