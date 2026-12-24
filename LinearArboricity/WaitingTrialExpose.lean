import LinearArboricity.WaitingTrialFull

/-! No real-only component survives the first transfer. A part
that remains saturated retains every one of its original edges. -/

open Finset SimpleGraph
open scoped Classical

namespace LinearArboricity.Terminal.Project
open Transfer Protect Sequence Directions Trace Links Free.Slots

variable {V W I : Type*} [Fintype W] [Fintype V] [Fintype I] {G H M : SimpleGraph V}
    {L F : SimpleGraph W} {p : W → W → Bool} {T : Finset W} {X : Finset V}
    {d K k l m : ℕ} {S : Finset (Sym2 V)} {φ : Sym2 W → Sym2 V}
    {μ : I → V → ℝ} {R : I → ℝ} {C : Finset (W × Bool)}

lemma used_mono (hs : F ≤ L) (T : Finset W) (p : W → W → Bool) (a : W × Bool) :
    usedAt F T p a ⊆ usedAt L T p a := by
  intro u hu
  obtain ⟨hu,he⟩ := mem_filter.mp hu
  exact mem_filter.mpr ⟨(mem_neighborFinset _ _ _).mpr (hs ((mem_neighborFinset _ _ _).mp hu)),he⟩

lemma Fits.mono (h : Fits L T p) (hs : F ≤ L) : Fits F T p :=
  fun a => (card_le_card (used_mono hs T p a)).trans (h a)

lemma Saturated.retains (h : Saturated F T p C) (hf : Fits L T p) (hs : F ≤ L) :
    Saturated L T p C ∧ sector L T p C ≤ F := by
  have he (a) (ha : a ∈ C) : usedAt F T p a = usedAt L T p a :=
    eq_of_subset_of_card_le (used_mono hs _ _ _) ((hf a).trans_eq (h.filled a ha).symm)
  have hh (v u) (hu : L.Adj v u) (hv : slot T p v u ∈ C) : F.Adj v u := by
    have hu' : u ∈ usedAt L T p (slot T p v u) :=
      mem_filter.mpr ⟨(mem_neighborFinset _ _ _).mpr hu,rfl⟩
    rw [← he _ hv] at hu'
    exact (mem_neighborFinset _ _ _).mp (mem_filter.mp hu').1
  refine ⟨⟨?_,fun a ha => by rw [← he _ ha,h.filled _ ha]⟩,fun v u hu => hh v u hu.1 hu.2.1⟩
  intro v u hu
  exact ⟨fun hv => (h.closed _ _ (hh v u hu hv)).mp hv,
    fun hv => (h.closed _ _ (hh u v hu.symm hv)).mp hv⟩

def Exposed (L : SimpleGraph W) (T : Finset W) (p : W → W → Bool) :=
  ∀ C, Saturated L T p C → C = ∅

theorem expose (hd : Transfer.Large K d) (hk : r0*12+6 ≤ K)
    (hrec : Transfer.Receiver G H M X)
    (he : Transfer.Eligible G M S d) (hμ : Measures μ R K d)
    (hg : Girth L (blockSize d 1000)) (hr : Sparse L T (blockSize d 500))
    (hi : Set.InjOn φ L.edgeSet) (hw : Windows L (eligible L φ S) (blockSize d 500) 10)
    (hf : Fits L T p) :
    ∃ B, Transferred G H M X S μ R d B ∧ Exposed (after L φ B) T p := by
  let J := {C // Minimal L T p C}
  let A := fun i : J => sector L T p i.val
  have hj (i j : J) (e) (hx : e ∈ (A i).edgeSet) (hy : e ∈ (A j).edgeSet) : i = j := by
    induction e using Sym2.inductionOn with
    | _ v w => exact Subtype.ext (i.property.unique j.property hx.2.1 hy.2.1)
  obtain ⟨B,hB,hb⟩ := first hd hk hrec he hμ hg hr hi hw
    (fun _ => sector_le) (fun i => i.property.core) (fun i => i.property.branches)
    (fun i => i.property.adj) hj
  refine ⟨B,hB,?_⟩
  intro C hc
  by_contra hn
  obtain ⟨hC,hC'⟩ := hc.retains hf (after_le _ _ _)
  obtain ⟨D,hD,hm⟩ := hC.minimal_part (nonempty_iff_ne_empty.mpr hn)
  have ha : sector L T p D ≤ after L φ B := by
    intro v u hu
    exact hC' ⟨hu.1,hD hu.2.1,hD hu.2.2⟩
  obtain ⟨e,he,ht⟩ := hb ⟨D,hm⟩
  exact gone L φ B e ht (edgeSet_mono ha he)

end LinearArboricity.Terminal.Project
