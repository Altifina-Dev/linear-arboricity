import LinearArboricity.WaitingHalveActivate
import LinearArboricity.WaitingHalveSupply

/-! All divisions from the activation threshold down to cost two. -/

open Finset SimpleGraph Real
open scoped Classical

namespace LinearArboricity.Channel
open Payment Fragments Scale Splitting Terminal Terminal.Project
  Terminal.Links Terminal.Directions Terminal.Sequence Terminal.Free.Slots

universe u

variable {V : Type u} [Fintype V] {b : Setup V} {i : b.Time} {s : Position b i.val}
    {A : Finset (Finset V)} {D : b.Tasks i} {k r n m z c : ℕ}
    {I U : Type u} [Fintype I] [Fintype U]

def Supplied (b : Setup V) (i : b.Time) (s : Position b i.val)
    (A : Finset (Finset V)) (D : b.Tasks i) : Prop :=
  ∃ (W I U : Type u) (_ : Fintype W) (_ : Fintype I) (_ : Fintype U),
    Nonempty (Endgame.Supply b i s A D ⌊L2 b.d^25⌋₊ W I U)

theorem Activated.all (h : Endgame.Parameters b) (p : Activated b i s A D k r z I U)
    (hk : Stage.Dyadic k) (hc : 2 ≤ k) : Supplied b i s A D := by
  obtain ⟨l,rfl⟩ := hk
  cases l with
  | zero => norm_num at hc
  | succ l =>
    clear hc
    induction l generalizing r I with
    | zero => exact ⟨_,_,_,inferInstance,inferInstance,inferInstance,⟨p.supply h⟩⟩
    | succ l ih =>
      rw [pow_succ'] at p
      have hd : 2 ∣ 2^(l+1) := by rw [pow_succ]; exact dvd_mul_left _ _
      obtain ⟨p'⟩ := p.down h (by positivity) hd
      exact ih p'

theorem RoundBoard.supply
    (p : RoundBoard b i s A D ⌊L2 b.d^25⌋₊ (dyadicBelow (log b.w)) r z 3 I U)
    (params : Endgame.Parameters b) (course : Course b i s A D ⌊L2 b.d^25⌋₊)
    (hr : 2^r*dyadicBelow (log b.w) = b.ks.get i) (hz : z ≤ r)
    (hg : ∀ j, Girth (p.graph j) (blockSize b.d 1000)) (h : p.Clean) :
    Supplied b i s A D := by
  obtain ⟨hx,hy⟩ := dyadic_bounds b.scales.one
  have hl : log b.w/2 ≤ dyadicBelow (log b.w) := by linarith only [hy]
  have hu : (dyadicBelow (log b.w):ℝ) ≤ 2*log b.w := by linarith only [hx,b.scales.one]
  obtain ⟨q⟩ := p.activate params course hr hz hl hu hg h
  exact q.all params ⟨_,rfl⟩ (le_trans (by decide) (params.reserve hl hu).lower)

end LinearArboricity.Channel
