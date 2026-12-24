import LinearArboricity.WaitingSeatTransfer

/-! From the first signs at cost two to the joint tests for the
two children. The receiver lives on the host vertex type V. All
groups are represented on the expanded vertex type W. -/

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

theorem split [Nonempty J] [Nonempty W] (hd : Transfer.Large K d) (hk : r0*12+6 ≤ K)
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
  obtain ⟨B,y,hb,hy,hc,ho⟩ := second hd hk hrec he hμ D hdeg hg hr hi hw
  have ha := after_le L φ B
  have hg' : Girth (after L φ B) (blockSize d 1000) := by
    intro v p hp
    have hh := hg v _ (hp.mapLe ha)
    rwa [← Walk.length_edges,sub_edges,Walk.length_edges] at hh
  have hdeg' (v) : (after L φ B).degree v ≤ 4 :=
    le_trans (b := L.degree v) (by
      rw [← card_neighborFinset_eq_degree,← card_neighborFinset_eq_degree]
      exact card_le_card fun _ h => (mem_neighborFinset _ _ _).mpr
        (ha ((mem_neighborFinset _ _ _).mp h))) (hdeg v)
  have he' : Function.Injective (shuffle y ∘ pos) := (shuffle_twice y).injective.comp hp
  have hv (v) : ∑ i ∈ atHub node v, value (coeff i)*value ((shuffle y ∘ pos) i).2 = 0 := by
    simpa only [Function.comp_apply,shuffle_sign] using hs v
  obtain ⟨label,sign,c⟩ := ready hd hk hdeg' hg' hu hv hw' hP hu' he'
    (fun i => (hf i).shuffle ha y) hc ho
  exact ⟨B,y,label,sign,hb,hy,c⟩

end LinearArboricity.Terminal.Project
