import LinearArboricity.FullBindTransfer
import LinearArboricity.RoundSchedule
import LinearArboricity.RoundEnter

/-! The original pairs and their schedule stay fixed while
the graphs shrink. Only the set of blocked vertices grows. -/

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
open Sockets

variable {G F : I → SimpleGraph V} {Y : Finset V} {f : I → V → Fin 3}

variable {p : RoundBoard b i s A D n k r z m I U}

theorem Scheduled.tied_choice (h : Course b i s A D n)
    (a : Scheduled p G F Z Y f) (hn : n = ⌊L2 b.d^25⌋₊)
    (he : 2^r*k = b.ks.get i) (hs : Payment.sep b.w i.val ≤ 4*k) (hm : m < 3)
    {R : I → V → Finset V} (ha : ∀ j, Request (p.graph j) (R j) k)
    (g : Wiring I V k) (hg : Bonds g p.labels p.graph) :
    Bind.Choice g p.labels p.graph R b.d p.X (fun j => Body.weight b.d (D j).J) := by
  subst n
  intro t
  let j := t.val.1
  let H := Turn.plain (p.graph j) (R j)
  have ht : H ≤ p.graph j := fun _ _ hxy => hxy.1
  have ht' := ht.trans (a.child j)
  have hk := (separation_cost (b := b) (i := i) hs).2
  refine many_or_heavy (H := H) (F := F j) (Z := Z) (B := Bind.ports t) (X := p.X)
    h.matches_task p.tests.book p.tests.families he hs b.opening.order
    (fun x hx y hy hxy => a.inside j x hx y hy (ht' hxy))
    (fun x => (card_le_card (critical_mono ht' x)).trans (a.few j x)) t.property.2.2
    ?_ j (fun _ hj _ hv => Bind.no_outer t.property.1 hj hv)
    (fun _ hx => Bind.supply t.property.1 hg (p.asks ha) (le_trans (by norm_num) hk)
      hx t.property.2.1)
  intro x _
  refine (card_le_card ?_).trans ((a.blocked j x).trans (by omega))
  intro y hy
  exact mem_inter.mpr ⟨(mem_neighborFinset _ _ _).mpr (ht
    ((mem_neighborFinset _ _ _).mp (mem_inter.mp hy).1)),(mem_inter.mp hy).2⟩

end RoundBoard

end LinearArboricity.Channel
