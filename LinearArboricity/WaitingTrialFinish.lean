import LinearArboricity.WaitingTrialSector

/-! Second transfer after the trial graph is exposed. The estimate
on each hub includes its two auxiliary positions. -/

open Real Finset SimpleGraph
open scoped Classical

namespace LinearArboricity.Terminal.Project
open Transfer Protect Sequence Directions Trace Links Signs Free.Slots

universe u

variable {V A W U J : Type u} {I Y : Type*} [Fintype W] [Fintype V] [Fintype I]
    [Fintype A] [Fintype U] [Fintype J] [Fintype Y]
    {G H M : SimpleGraph V} {L : SimpleGraph W} {T : Finset W} {D : Input W I U}
    {X : Finset V} {d K k : ℕ} {S : Finset (Sym2 V)} {φ : Sym2 W → Sym2 V}
    {μ : Y → V → ℝ} {R : Y → ℝ} {P : U → J} {w : J → ℝ}
    {β ε : ℝ} {p : W → W → Bool} {score : A → ↥T → ℝ} {sample : A → Finset ↥T}

structure Limits (D : Input W I U) (P : U → J) (w : J → ℝ) (k K d : ℕ) : Prop where
  equal : ∀ u, ∑ i ∈ atHub D.node u, value (D.side i) = 0
  load : ∀ u, (atHub D.node u).card + 2 ≤ d^K
  fee : ∀ u, ((atHub D.node u).card:ℝ) + 2 ≤ 2*w (P u)
  count : ∀ j, (univ.filter fun v => P v = j).card ≤ k
  nonneg : ∀ j, 0 ≤ w j

omit [Fintype U] [Fintype J] [Fintype A] in
lemma Input.FitsIn.four (h : D.FitsIn L T p) (v : W) : L.degree v ≤ 4 := by
  have hh := D.total L T p v
  rw [Fintype.sum_bool] at hh
  have he := h (v,true)
  have he' := h (v,false)
  by_cases hv : v ∈ T <;> simp only [slots,hv,if_true,Bool.false_eq_true,if_false] at he he' <;> omega

theorem finish [Nonempty J] [Nonempty W] (hd : Transfer.Large K d) (hk : r0*12+6 ≤ K)
    (hrec : Transfer.Receiver G H M X)
    (he : Transfer.Eligible G M S d) (hμ : Measures μ R K d)
    (hg : Girth L (blockSize d 1000)) (hr : Sparse L T (blockSize d 500))
    (hi : Set.InjOn φ L.edgeSet) (hw : Windows L (eligible L φ S) (blockSize d 500) 10)
    (hf : D.FitsIn L T p) (hx : Exposed L T p)
    (hb : Margins T score sample P β ε) (hl : Limits D P w k K d) :
    ∃ (B : Finset ↥S) (Z : Finset W) (Q : Finset (Option U))
      (s : Sym2 W → Bool) (C : Free.Slots L s)
      (pos : D.Choice L T p Q → Position W (Extra Q)) (y : W → Bool), ∃ label sign,
        Transferred G H M X S μ R d B ∧ Awards T score sample P β ε Z Q ∧
        (D.pad L T p).Placement Z p Q C pos ∧ (∀ v ∈ Z, y v = false) ∧
        Ready (C.restrict (after_le L φ B)) y (shuffle y ∘ pos)
          ((D.pad L T p).outlet Q) ((D.pad L T p).coeff Q) P w k d label sign := by
  obtain ⟨Z,Q,s,C,pos,hZ,hp⟩ := hb.place hf hx hl.equal
  have hu (v) : (atHub ((D.pad L T p).outlet Q) v).card ≤ d^K :=
    (D.load L T p Q v).trans (hl.load v)
  have hu' (v) : ((atHub ((D.pad L T p).outlet Q) v).card:ℝ) ≤ 2*w (P v) := by
    refine le_trans (Nat.cast_le.mpr (D.load L T p Q v)) ?_
    push_cast
    exact hl.fee v
  obtain ⟨B,y,label,sign,ht,hy,hr⟩ := split hd hk hrec he hμ C hf.four hg
    (sparse_sub hr le_rfl hZ.subset) hi hw hu hp.balanced hl.nonneg hl.count hu'
    hp.distinct hp.free
  exact ⟨B,Z,Q,s,C,pos,y,label,sign,ht,hZ,hp,hy,hr⟩

end LinearArboricity.Terminal.Project
