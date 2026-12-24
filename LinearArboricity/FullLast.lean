import LinearArboricity.FullLastFinish
import LinearArboricity.FullLastStep
import LinearArboricity.FullLastActivate
import LinearArboricity.FullLastFlat
import LinearArboricity.RoundActivation

/-! The marked main stage after the first prescribed split. -/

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

variable [Nonempty V]

theorem Activated.end_marked (params : Endgame.Parameters b)
    (ht : b.θ ≤ 1) (hd : Transfer.Large Endgame.power b.d)
    (p : Activated b i s A D 2 r z I U)
    (hfit : SocketRoom σ S p.L (marks p.labels) 2) :
    ∃ c : ColorsAt b i s A, ExitReady c ∧ Placed σ S c := by
  apply (p.supply params).finish_marked ht hd
  change SocketRoom σ S p.L (fun w v => ∑ j, (p.labels.tags j w v).card) 2
  have he : (fun w v => ∑ j, (p.labels.tags j w v).card) = marks p.labels := by
    funext w v
    exact (sum_congr rfl fun j _ => (pile_size p.labels j w v).symm).trans
      (Turn.capacity_total p.labels w v)
  rwa [he]

theorem Activated.all_marked (params : Endgame.Parameters b)
    (ht : b.θ ≤ 1) (hd : Transfer.Large Endgame.power b.d)
    (p : Activated b i s A D k r z I U)
    (hfit : SocketRoom σ S p.L (marks p.labels) k)
    (hk : Stage.Dyadic k) (hc : 2 ≤ k) :
    ∃ c : ColorsAt b i s A, ExitReady c ∧ Placed σ S c := by
  obtain ⟨l,rfl⟩ := hk
  cases l with
  | zero => norm_num at hc
  | succ l =>
    clear hc
    induction l generalizing r I with
    | zero => exact p.end_marked params ht hd hfit
    | succ l ih =>
      revert hfit p
      rw [pow_succ' (2:ℕ) (l+1)]
      intro p hfit
      have he : 2 ∣ 2^(l+1) := by rw [pow_succ]; exact dvd_mul_left _ _
      obtain ⟨q,hq⟩ := p.down_marked params (by positivity) he hfit
      exact ih q hq

namespace RoundBoard

theorem supply_marked
    (p : RoundBoard b i s A D ⌊L2 b.d^25⌋₊ (dyadicBelow (log b.w)) r z 3 I U)
    (params : Endgame.Parameters b) (course : Course b i s A D ⌊L2 b.d^25⌋₊)
    (ht : b.θ ≤ 1) (hd : Transfer.Large Endgame.power b.d)
    (hr : 2^r*dyadicBelow (log b.w) = b.ks.get i) (hz : z ≤ r)
    (hg : ∀ j, Girth (p.graph j) (blockSize b.d 1000)) (h : p.Clean)
    (hfit : SocketRoom σ S p.graph (marks p.labels) (dyadicBelow (log b.w))) :
    ∃ c : ColorsAt b i s A, ExitReady c ∧ Placed σ S c := by
  obtain ⟨hx,hy⟩ := dyadic_bounds b.scales.one
  have hl : log b.w/2 ≤ dyadicBelow (log b.w) := by linarith only [hy]
  have hu : (dyadicBelow (log b.w):ℝ) ≤ 2*log b.w := by linarith only [hx,b.scales.one]
  obtain ⟨q,hq⟩ := p.activate_marked params course hr hz hl hu hg h hfit
  exact q.all_marked params ht hd hq ⟨_,rfl⟩ (le_trans (by decide) (params.reserve hl hu).lower)

set_option maxHeartbeats 800000 in
theorem Scheduled.last
    {p : RoundBoard b i s A D ⌊L2 b.d^25⌋₊ (2*(2*k)) r z 1 I U}
    {G F : I → SimpleGraph V} {Z Y : Finset V} {f : I → V → Fin 3} {R : I → Bag V}
    (a : Scheduled p G F Z Y f) (course : Course b i s A D ⌊L2 b.d^25⌋₊)
    (params : Endgame.Parameters b) (ht : b.θ ≤ 1) (hd : Transfer.Large Endgame.power b.d)
    (he : 2^r*(2*(2*k)) = b.ks.get i) (hs : Payment.sep b.w i.val = 2*(2*(2*k)))
    (hz : z ≤ r) (hdist : Distribution S R) (hsep : ∀ j, Separate σ (R j))
    (hspace : ∀ j v, (p.graph j).degree v + (Turn.rows p.labels j v).card +
      (row σ (R j) v).card ≤ 2*(2*(2*k))) :
    ∃ c : ColorsAt b i s A, ExitReady c ∧ Placed σ S c := by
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
  exact t.supply_marked params course ht hd (by rwa [pow_add,mul_assoc]) (by omega)
    hg hclean hfit

end RoundBoard

end LinearArboricity.Channel
