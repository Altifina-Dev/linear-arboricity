import LinearArboricity.PrimeFlatBoard

/-! From the end of the three prescribed rounds down to the
activation cost. Each level preserves the count of transfer
rounds and the defect budget. -/

open Finset SimpleGraph Real
open scoped Classical

namespace LinearArboricity.Channel.RoundBoard
open Payment Fragments Scale Splitting Transfer Potential Separation
open Terminal.Directions Terminal.Links

universe u

variable {V : Type u} [Fintype V] {b : Setup V} {i : b.Time} {s : Position b i.val}
    {A : Finset (Finset V)} {D : b.Tasks i} {k r n z l m : ℕ}
    {I U : Type u} [Fintype I] [Fintype U]

theorem down (h : Course b i s A D n) (p : RoundBoard b i s A D n (2^l*k) r z 3 I U)
    (hp : p.Clean) (he : 2^r*(2^l*k) = b.ks.get i) (hi : Fintype.card I = 2^r)
    (hk : 2 ∣ k) (hk' : 0 < k)
    (hg : ∀ j, Girth (p.graph j) (blockSize b.d 1000)) :
    ∃ (J W : Type u) (_ : Fintype J) (_ : Fintype W)
      (p' : RoundBoard b i s A D n k (r+l) z 3 J W),
      p'.Clean ∧ Fintype.card J = 2^(r+l) ∧ ∀ j, Girth (p'.graph j) (blockSize b.d 1000) := by
  induction l generalizing k with
  | zero =>
    revert hg hp p
    rw [pow_zero,one_mul,Nat.add_zero]
    intro p hp hg
    exact ⟨I,U,inferInstance,inferInstance,p,hp,hi,hg⟩
  | succ l ih =>
    rw [pow_succ,Nat.mul_assoc (2^l)] at he
    revert hg hp p
    rw [pow_succ,Nat.mul_assoc (2^l)]
    intro p hp hg
    obtain ⟨J,W,fJ,fW,p',hp',hi',hg'⟩ := ih p hp he (dvd_mul_right _ _) (by positivity) hg
    have hu : 2^(r+l)*(2*k) = b.ks.get i := by
      rwa [pow_add,mul_assoc]
    obtain ⟨p'',hp'',hg''⟩ := flat h p' hp' hu hi' hk hk' hg'
    rw [← Nat.add_assoc]
    refine ⟨J × Bool,W,inferInstance,inferInstance,p'',hp'',?_,hg''⟩
    rw [Fintype.card_prod,Fintype.card_bool,hi',pow_succ]

end LinearArboricity.Channel.RoundBoard
