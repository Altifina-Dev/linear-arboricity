import LinearArboricity.WaitingSeatSplit

/-! An empty set of bodies needs no charge. Give the reversal
procedure a single unused index and discard the vacuous bound. -/

open Real Finset SimpleGraph
open scoped Classical

namespace LinearArboricity.Terminal.Project
open Transfer Protect Sequence Directions Trace Links Signs Free.Slots

universe u

variable {V A W U : Type u} {J I Y : Type*} [Fintype W] [Fintype V] [Fintype I]
    [Fintype A] [Fintype U] [Fintype J] [Fintype Y]
    {G H M : SimpleGraph V} {L : SimpleGraph W} {s : Sym2 W → Bool} {T : Finset W}
    {X : Finset V} {d K k : ℕ} {S : Finset (Sym2 V)} {φ : Sym2 W → Sym2 V}
    {μ : Y → V → ℝ} {R : Y → ℝ} {pos : I → Position W A}
    {node : I → Option U} {coeff : I → Bool} {P : U → J} {w : J → ℝ}

theorem split_any [Nonempty W] (hd : Transfer.Large K d) (hk : r0*12+6 ≤ K)
    (hrec : Transfer.Receiver G H M X)
    (he : Transfer.Eligible G M S d) (hμ : Measures μ R K d)
    (D : Free.Slots L s) (hdeg : ∀ v, L.degree v ≤ 4)
    (hg : Girth L (blockSize d 1000)) (hr : Sparse L T (blockSize d 500))
    (hi : Set.InjOn φ L.edgeSet) (hw : Windows L (eligible L φ S) (blockSize d 500) 10)
    (hu : ∀ v, (atHub node v).card ≤ d^K)
    (hs : ∀ v, ∑ i ∈ atHub node v, value (coeff i)*value (pos i).2 = 0)
    (hw' : ∀ j, 0 ≤ w j) (hP : ∀ j, (univ.filter fun v => P v = j).card ≤ k)
    (hu' : ∀ v, ((atHub node v).card:ℝ) ≤ 2*w (P v))
    (hp : Function.Injective pos) (hf : ∀ i, D.MateFree (fun _ => false) (pos i)) :
    ∃ B y label sign, Transferred G H M X S μ R d B ∧ (∀ v ∈ T, y v = false) ∧
      Ready (D.restrict (after_le L φ B)) y (shuffle y ∘ pos) node coeff P w k d label sign := by
  rcases isEmpty_or_nonempty J with hJ|hJ
  · haveI : IsEmpty U := ⟨fun u => isEmptyElim (P u)⟩
    obtain ⟨B,y,label,sign,ht,hy,hr⟩ := split
      (P := fun _ : U => ()) (w := fun _ => 0) (k := k)
      hd hk hrec he hμ D hdeg hg hr hi hw hu hs (fun _ => le_rfl)
      (by intros; simp) (fun u => isEmptyElim u) hp hf
    exact ⟨B,y,label,sign,ht,hy,⟨hr.plan.free,fun j => isEmptyElim j,hr.plan.size,
      hr.plan.localSize,hr.plan.familySize,hr.plan.tests⟩,hr.capacity,hr.tests⟩
  · exact split hd hk hrec he hμ D hdeg hg hr hi hw hu hs hw' hP hu' hp hf

end LinearArboricity.Terminal.Project
