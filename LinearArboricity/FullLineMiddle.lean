import LinearArboricity.FullLineNarrow

/-! Advancing the critical and socket bins together. -/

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

variable {F : I → SimpleGraph V} {m : ℕ}

theorem Narrow.halve (h : Course b i s A D n) {p : Board b i s A D n (2*k) r y I U}
    (sock : Narrow σ u₀ S R p (2*m)) (b₀ : Sharp p) (a : Middle p F (2*m)) (hk : 0 < k) (he : 2^r*(2*k) = b.ks.get i) :
    ∃ p' : Board b i s A D n k (r+1) y (I × Bool) U, ∃ R', Narrow σ u₀ S R' p' m ∧ Sharp p' ∧ Middle p' (F ∘ Prod.fst) m := by
  let c := fun j => flag (F j) b.S p.X b.rank (girth b.d)
  obtain ⟨p',R',hn,hz,hx,ho,ha⟩ := sock.static b₀ h hk he c
  refine ⟨p',R',hn,hz,⟨?_,?_⟩⟩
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

theorem Narrow.middle_run (h : Course b i s A D n) {l : ℕ} {p : Board b i s A D n k r y I U}
    {F : I → SimpleGraph V} (sock : Narrow σ u₀ S R p (2^l)) (b₀ : Sharp p) (a : Middle p F (2^l)) (he : 2^r*k = b.ks.get i)
    (hk : k = 2^l * Payment.sep b.w i.val) :
    ∃ (J : Type u) (_ : Fintype J)
      (p' : Board b i s A D n (Payment.sep b.w i.val) (r+l) y J U) (F' : J → SimpleGraph V),
      ∃ R', Narrow σ u₀ S R' p' 1 ∧ Sharp p' ∧ Middle p' F' 1 := by
  induction l generalizing k r I with
  | zero =>
    rw [pow_zero,one_mul] at hk
    subst k
    exact ⟨I,_,p,F,R,sock,b₀,a⟩
  | succ l ih =>
    let m := 2^l * Payment.sep b.w i.val
    rw [pow_succ',mul_assoc] at hk
    subst k
    rw [pow_succ'] at a sock
    have hm : 0 < m := Nat.mul_pos (pow_pos (by decide) _) (Payment.dyadic _ _).pos
    obtain ⟨p',R',hn,hz,a'⟩ := sock.halve h b₀ a hm he
    have hg : 2^(r+1)*m = b.ks.get i := by rw [pow_succ,mul_assoc]; exact he
    rw [show r+l.succ = r+1+l by omega]
    exact ih hn hz a' hg rfl


end LinearArboricity.Sockets.Line
