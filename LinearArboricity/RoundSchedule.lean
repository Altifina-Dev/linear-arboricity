import LinearArboricity.RoundStep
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

variable {G F : I → SimpleGraph V} {Y : Finset V} {f : I → V → Fin 3}

structure Scheduled (p : RoundBoard b i s A D n k r z m I U)
    (G F : I → SimpleGraph V) (Z Y : Finset V) (f : I → V → Fin 3) : Prop where
  current : p.X = Z ∪ Y
  recent : Recent b.G Y m
  inside : ∀ j, ∀ x ∈ b.S, ∀ y ∈ b.S, (G j).Adj x y → (F j).Adj x y
  few : ∀ j x, (critical (G j) (F j) b.S Z b.rank (girth b.d) x).card ≤ 2
  schedule : ∀ j, ThreeRounds (pairs (G j) (F j) b.S Z b.rank (girth b.d))
    (Payment.sep b.w i.val) (f j)
  child : ∀ j, p.graph j ≤ G j
  deals : ∀ j (a : Fin 3), a.val < m →
    Deals (pairs (G j) (F j) b.S Z b.rank (girth b.d)) (f j) a (p.graph j)
  blocked : ∀ j x, degIn (p.graph j) p.X x ≤ 2+4*m

variable {p : RoundBoard b i s A D n k r z m I U}

theorem Scheduled.choice (h : Course b i s A D n)
    (a : Scheduled p G F Z Y f) (hn : n = ⌊L2 b.d^25⌋₊)
    (he : 2^r*k = b.ks.get i) (hs : Payment.sep b.w i.val ≤ 4*k) (hm : m < 3)
    {R : I → V → Finset V} (ha : ∀ j, Request (p.graph j) (R j) k) :
    Turn.Choice p.labels p.graph R k b.d p.X (fun j => Body.weight b.d (D j).J) := by
  subst n
  intro t
  let j := t.val.1
  let H := Turn.plain (p.graph j) (R j)
  have ht : H ≤ p.graph j := fun _ _ hxy => hxy.1
  have ht' := ht.trans (a.child j)
  have hk := (separation_cost (b := b) (i := i) hs).2
  refine many_or_heavy (H := H) (F := F j) (Z := Z) (B := Turn.ports t) (X := p.X)
    h.matches_task p.tests.book p.tests.families he hs b.opening.order
    (fun x hx y hy hxy => a.inside j x hx y hy (ht' hxy))
    (fun x => (card_le_card (critical_mono ht' x)).trans (a.few j x)) t.property.2.2
    ?_ j (fun _ hj _ hv => Turn.no_outer t.property.1 hj hv)
    (fun _ hx => Turn.supply t.property.1 (p.asks ha) (le_trans (by norm_num) hk)
      hx t.property.2.1)
  intro x _
  refine (card_le_card ?_).trans ((a.blocked j x).trans (by omega))
  intro y hy
  exact mem_inter.mpr ⟨(mem_neighborFinset _ _ _).mpr (ht
    ((mem_neighborFinset _ _ _).mp (mem_inter.mp hy).1)),(mem_inter.mp hy).2⟩

theorem Scheduled.clean {p : RoundBoard b i s A D n k r z 3 I U}
    (a : Scheduled p G F Z Y f) : p.Clean :=
  ⟨F,Z,Y,a.current,a.recent,fun j => separated_of_rounds (a.few j) (a.child j)
    (L := fun _ => p.graph j) (fun _ => le_rfl) (fun d => a.deals j d d.isLt)⟩

end RoundBoard

end LinearArboricity.Channel
