import LinearArboricity.WaitingTrialFinish

/-! Applying both transfers on the same host, with one graph for
every cost-two group. -/

open Real Finset SimpleGraph
open scoped Classical

namespace LinearArboricity.Terminal.Project
open Transfer Protect Sequence Directions Trace Links Signs Free.Slots

universe u

variable {V A U J W : Type u} {I Y : Type*} [Fintype W] [Fintype V] [Fintype I]
    [Fintype A] [Fintype U] [Fintype J] [Fintype Y]
    {G H M : SimpleGraph V} {L : W → SimpleGraph V} {T : Finset (W × V)}
    {D : Input (W × V) I U} {X : Finset V} {d K k : ℕ} {S : Finset (Sym2 V)}
    {μ : Y → V → ℝ} {R : Y → ℝ} {P : U → J} {w : J → ℝ}
    {β ε : ℝ} {p : W × V → W × V → Bool} {score : A → ↥T → ℝ} {sample : A → Finset ↥T}

noncomputable def deleted (L : W → SimpleGraph V) (B : Finset ↥S) :=
  sheets (fun j => L j \ moved B)

theorem both [Nonempty J] [Nonempty W] [Nonempty V]
    (hd : Transfer.Large K d) (hk : r0*12+6 ≤ K)
    (hrec : Transfer.Receiver G H M X)
    (he : Transfer.Eligible G M S d) (hμ : Measures μ R K d)
    (hs : ∀ i, L i ≤ G) (hg : ∀ i, Girth (L i) (blockSize d 1000))
    (hr : Sparse (sheets L) T (blockSize d 500))
    (hi : ∀ i j, ∀ e ∈ (L i).edgeSet, e ∈ (L j).edgeSet → i = j)
    (hw : ∀ i, Windows (L i) S (blockSize d 500) 5)
    (hf : D.FitsIn (sheets L) T p)
    (hb : Margins T score sample P β ε) (hl : Limits D P w k K d) :
    ∃ (B : Finset ↥S) (B' : Finset ↥(survives S (blocked M B))) (Z : Finset (W × V))
      (Q : Finset (Option U)) (s : Sym2 (W × V) → Bool) (C : Free.Slots (deleted L B) s)
      (pos : D.Choice (deleted L B) T p Q → Position (W × V) (Extra Q))
      (y : W × V → Bool), ∃ label sign,
        Transferred G H M X S μ R d B ∧
        Transferred G (enlarge H M B) (remain M B) (X ∪ blocked M B)
          (survives S (blocked M B)) μ R d B' ∧
        Awards T score sample P β ε Z Q ∧
        (D.pad (deleted L B) T p).Placement Z p Q C pos ∧ (∀ v ∈ Z, y v = false) ∧
        Ready (C.restrict (after_le (deleted L B) (Sym2.map Prod.snd) B')) y (shuffle y ∘ pos)
          ((D.pad (deleted L B) T p).outlet Q) ((D.pad (deleted L B) T p).coeff Q)
          P w k d label sign := by
  obtain ⟨B,hB,hx⟩ := expose hd hk hrec he hμ (girth hg) hr (distinct hi)
    (windows hw).weaken hf.fits
  have hh : deleted L B ≤ sheets L := by
    rw [deleted,← after_sheets he]
    exact after_le _ _ _
  have hg' : Girth (deleted L B) (blockSize d 1000) := by
    intro v q h
    have hu := girth hg v _ (h.mapLe hh)
    rwa [← Walk.length_edges,sub_edges,Walk.length_edges] at hu
  have hw' := windows_second he hs hw (length_estimates hd (by decide : 1 ≤ 500)).2.2
    (Y := blocked M B) hB.ball B
  rw [after_sheets he] at hw' hx
  obtain ⟨B',Z,Q,s,C,pos,y,label,sign,h'⟩ := finish hd hk hB.receiver hB.survives hμ
    hg' (sparse_sub hr hh (Subset.refl _)) ((distinct hi).mono (edgeSet_mono hh))
    hw' (hf.mono hh) hx hb hl
  exact ⟨B,B',Z,Q,s,C,pos,y,label,sign,hB,h'⟩

end LinearArboricity.Terminal.Project
