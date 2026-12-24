import LinearArboricity.FullLast
import LinearArboricity.FullScopeLocated

/-! Stop the ordinary division at the power of two below log ω.
At this cost all the classes are separated, and the graph still
has the windows that will be used in the terminal split. -/

open Finset SimpleGraph Real
open scoped Classical

namespace LinearArboricity.Channel
open Payment Fragments Scale Splitting Terminal Terminal.Project
  Terminal.Links Terminal.Directions Terminal.Sequence Terminal.Free.Slots

universe u

variable {V : Type u} [Fintype V] {b : Setup V} {i : b.Time} {s : Position b i.val}
    {A : Finset (Finset V)} {D : b.Tasks i} {k r n m z c : ℕ}
    {I U : Type u} [Fintype I] [Fintype U]

open Sockets

variable {σ : Spec V} {S : Bag V}



def Divided (b : Setup V) (i : b.Time) (s : Position b i.val) (A : Finset (Finset V))
    (D : b.Tasks i) (σ : Spec V) (S : Bag V) : Prop :=
  ∃ (r z : ℕ) (I U : Type u) (_ : Fintype I) (_ : Fintype U)
      (p : Activated b i s A D (dyadicBelow (log b.w)) r z I U) (R : I → Bag V),
    Located σ S R p.L (marks p.labels) (dyadicBelow (log b.w))

namespace RoundBoard

set_option maxHeartbeats 800000 in
theorem Scheduled.divide
    {p : RoundBoard b i s A D ⌊L2 b.d^25⌋₊ (2*(2*k)) r z 1 I U}
    {G F : I → SimpleGraph V} {Z Y : Finset V} {f : I → V → Fin 3} {R : I → Bag V}
    (a : Scheduled p G F Z Y f) (course : Course b i s A D ⌊L2 b.d^25⌋₊)
    (params : Endgame.Parameters b)
    (he : 2^r*(2*(2*k)) = b.ks.get i) (hs : Payment.sep b.w i.val = 2*(2*(2*k)))
    (hz : z ≤ r) (hdist : Distribution S R) (hsep : ∀ j, Separate σ (R j))
    (hspace : ∀ j v, (p.graph j).degree v + (Turn.rows p.labels j v).card +
      (row σ (R j) v).card ≤ 2*(2*(2*k))) :
    Divided b i s A D σ S := by
  obtain ⟨l,hl⟩ := levels b i
  have hh : k = 2^l * dyadicBelow (log b.w) := by omega
  subst k
  have hroom : SocketRoom σ S p.graph (marks p.labels) (2*(2*(2^l*dyadicBelow (log b.w)))) :=
    ⟨R,hdist,hsep,hspace⟩
  obtain ⟨_,_,h₂,a₂⟩ := a.advance_marked course rfl he (by simpa using hs) (by decide) hroom
  obtain ⟨q,_,h₃,a₃⟩ := a₂.advance_marked course rfl (again he)
    (by rw [hs]; norm_num; ring) (by decide) h₂
  have hk : 0 < dyadicBelow (log b.w) := pow_pos (by decide : 0 < 2) _
  have he' := again (again he)
  obtain ⟨J,W,fJ,fW,t,hfit,hclean,_,hg⟩ := down_marked course q h₃ a₃.clean he'
    (q.cardinal he' (by positivity)) (even_cost b) hk a₃.long
  obtain ⟨hx,hy⟩ := dyadic_bounds b.scales.one
  have hl' : log b.w/2 ≤ dyadicBelow (log b.w) := by linarith only [hy]
  have hu : (dyadicBelow (log b.w):ℝ) ≤ 2*log b.w := by linarith only [hx,b.scales.one]
  obtain ⟨u,T,hd,hs,hv⟩ := t.activate_marked params course
    (by rwa [pow_add,mul_assoc]) (by omega) hl' hu hg hclean hfit
  exact ⟨_,_,_,_,_,_,u,T,hd,hs,hv⟩

end RoundBoard

end LinearArboricity.Channel
