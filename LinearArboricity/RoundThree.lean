import LinearArboricity.RoundLimits
import LinearArboricity.RoundNext
import LinearArboricity.RoundStart
import LinearArboricity.WaitingLinkScale

/-! At the end of the third round each remaining real graph
has large girth, and retains the clean-window witness. -/

open Finset SimpleGraph Real
open scoped Classical

namespace LinearArboricity.Channel
open Payment Fragments Scale Splitting Transfer Potential

universe u

variable {V : Type u} [Fintype V] {b : Setup V} {i : b.Time} {s : Position b i.val}
    {A : Finset (Finset V)} {D : b.Tasks i} {k r n y : ℕ}
    {I U : Type u} [Fintype I] [Fintype U]

open Separation

variable {m z : ℕ} {Z : Finset V}


namespace RoundBoard

open LinearArboricity.Terminal.Directions LinearArboricity.Terminal.Links

theorem Scheduled.long {p : RoundBoard b i s A D n k r z 3 I U}
    {G F : I → SimpleGraph V} {Y : Finset V} {f : I → V → Fin 3}
    (a : Scheduled p G F Z Y f) (j : I) : Girth (p.graph j) (blockSize b.d 1000) := by
  have hh := separated_of_rounds (a.few j) (a.child j) (L := fun _ => p.graph j)
    (fun _ => le_rfl) (fun d => a.deals j d d.isLt)
  exact hh.girth b.opening.order (fun x hx y hy hxy => a.inside j x hx y hy (a.child j hxy))

theorem again {t : ℕ} (h : 2^r*(2*t) = k) : 2^(r+1)*t = k := by
  rwa [pow_succ,mul_assoc]

set_option maxHeartbeats 800000 in
theorem three (h : Course b i s A D n)
    {p : RoundBoard b i s A D n (2*(2*(2*k))) r z 0 I U}
    {G F : I → SimpleGraph V} {Y : Finset V} {f : I → V → Fin 3}
    (a : Scheduled p G F Z Y f) (hn : n = ⌊L2 b.d^25⌋₊)
    (he : 2^r*(2*(2*(2*k))) = b.ks.get i) (hs : Payment.sep b.w i.val = 2*(2*(2*k))) :
    ∃ (q : RoundBoard b i s A D n k (r+3) (z+3) 3 (((I × Bool) × Bool) × Bool) U),
      q.Clean ∧ (∀ j, Girth (q.graph j) (blockSize b.d 1000)) ∧ 2^(r+3)*k = b.ks.get i := by
  obtain ⟨_,_,a₁⟩ := a.advance h hn he (by simpa using hs) (by decide)
  obtain ⟨_,_,a₂⟩ := a₁.advance h hn (again he) (by simpa using hs) (by decide)
  obtain ⟨_,_,a₃⟩ := a₂.advance h hn (again (again he)) (by rw [hs]; norm_num; ring) (by decide)
  exact ⟨_,a₃.clean,a₃.long,again (again (again he))⟩

end RoundBoard

end LinearArboricity.Channel
