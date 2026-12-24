import LinearArboricity.WaitingBlocksCosts

/-! The two receiver transfers, with the packing budgets allocated
in blocks of Λ₂^47 groups. -/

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

variable {group : U → W} {m : ℕ}

omit [Fintype J] in
lemma block_count (hi : ∀ j, Set.InjOn group ↑(univ.filter fun v => P v = j))
    (hm : 0 < m) (b : J × Blocks W m) :
    (bin (divide P group m) b).card ≤ m := by
  rw [bin_eq]
  exact divide_count hi hm _

theorem two_rounds [Nonempty J] [Nonempty W] [Nonempty V]
    (hd : Transfer.Large K d) (hk : r0*12+6 ≤ K)
    (hrec : Transfer.Receiver G H M X)
    (he : Transfer.Eligible G M S d) (hμ : Measures μ R K d)
    (hs : ∀ i, L i ≤ G) (hg : ∀ i, Girth (L i) (blockSize d 1000))
    (hr : Sparse (sheets L) T (blockSize d 500))
    (hi : ∀ i j, ∀ e ∈ (L i).edgeSet, e ∈ (L j).edgeSet → i = j)
    (hw : ∀ i, Windows (L i) S (blockSize d 500) 5)
    (hf : D.FitsIn (sheets L) T p)
    (hgroup : ∀ j, Set.InjOn group ↑(univ.filter fun v => P v = j)) (hm : 0 < m)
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
          (divide P group m) (fun b => w b.1) m d label sign := by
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
  have hf' : D.FitsIn (deleted L B) T p := hf.mono hh
  obtain ⟨Z,Q,s,C,pos,hZ,hp⟩ := hb.place hf' hx hl.equal
  have hu (v) : (atHub ((D.pad (deleted L B) T p).outlet Q) v).card ≤ d^K :=
    (D.load _ T p Q v).trans (hl.load v)
  have hu' (v) : ((atHub ((D.pad (deleted L B) T p).outlet Q) v).card:ℝ) ≤
      2*w (divide P group m v).1 := by
    refine le_trans (Nat.cast_le.mpr (D.load _ T p Q v)) ?_
    push_cast
    exact hl.fee v
  obtain ⟨B',y,label,sign,ht,hy,hr'⟩ := split (P := divide P group m) (w := fun b => w b.1)
    hd hk hB.receiver hB.survives hμ C hf'.four hg' (sparse_sub hr hh hZ.subset)
    ((distinct hi).mono (edgeSet_mono hh)) hw' hu hp.balanced
    (fun b => hl.nonneg b.1) (block_count hgroup hm) hu' hp.distinct hp.free
  exact ⟨B,B',Z,Q,s,C,pos,y,label,sign,hB,ht,hZ,hp,hy,hr'⟩

end LinearArboricity.Terminal.Project
