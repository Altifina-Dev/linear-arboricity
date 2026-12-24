import LinearArboricity.WaitingBlocksVerified
import LinearArboricity.WaitingBlocksVacant

/-! The terminal theorem retaining individual costs as well as
the aggregate side estimate, including an empty index set. -/

open Real Finset SimpleGraph
open scoped Classical

namespace LinearArboricity.Terminal.Project
open Transfer Protect Sequence Directions Trace Links Signs Free.Slots Fragments TagTest

universe u

variable {V A U J W : Type u} {I Y : Type*} [Fintype W] [Fintype V] [Fintype I]
    [Fintype A] [Fintype U] [Fintype J] [Fintype Y]
    {G H M : SimpleGraph V} {L : W → SimpleGraph V} {T : Finset (W × V)}
    {D : Input (W × V) I U} {X : Finset V} {d K k : ℕ} {S : Finset (Sym2 V)}
    {μ : Y → V → ℝ} {R : Y → ℝ} {P : U → J} {w : J → ℝ}
    {β ε : ℝ} {p : W × V → W × V → Bool} {score : A → ↥T → ℝ} {sample : A → Finset ↥T}


variable {tags : J → W → V → Finset I} {large : J → Prop} {group : U → W}
    {q t : ℝ} {task : J → Payment.Task V k}

theorem terminal_any [Nonempty W] [Nonempty V]
    (hd : Transfer.Large K d) (hk : r0*12+6 ≤ K)
    (hrec : Transfer.Receiver G H M X)
    (he : Transfer.Eligible G M S d) (hμ : Measures μ R K d)
    (hs : ∀ i, L i ≤ G) (hg : ∀ i, Girth (L i) (blockSize d 1000))
    (hr : Sparse (sheets L) T (blockSize d 500))
    (hi : ∀ i j, ∀ e ∈ (L i).edgeSet, e ∈ (L j).edgeSet → i = j)
    (hw : ∀ i, Windows (L i) S (blockSize d 500) 5)
    (hf : D.FitsIn (sheets L) T p)
    (hb : Margins T score sample P β ε) (hl : Limits D P w k K d)
    (hgroup : Groups D tags P group large)
    (hc : Fintype.card W * (2:ℝ) = k) (hp : 0 < (k : ℝ))
    (hm : (K:ℝ) ≤ Scale.L2 d ^ 2000)
    (ht : ∀ j i v, v ∉ Body.verts (task j).J → tags j i v = ∅)
    (hz : Subjects task d q t) (Xtest : Finset V)
    {Test : Finset (W × V) → (I → Bool) → Prop} (htest : Admissible tags large d K k Test U) :
    ∃ (B : Finset ↥S) (B' : Finset ↥(survives S (blocked M B))) (Z : Finset (W × V))
      (Q : Finset (Option U)) (C : W → Bool → SimpleGraph V) (z : I → Bool),
        Transferred G H M X S μ R d B ∧
        Transferred G (enlarge H M B) (remain M B) (X ∪ blocked M B)
          (survives S (blocked M B)) μ R d B' ∧
        Awards T score sample P β ε Z Q ∧ Test Z z ∧
        Fees W D P w (blockSize d 47) d β ε z ∧
        Verified K large (fun i => (L i \ moved B) \ moved B') D tags p P (inflated W (blockSize d 47) d k w) Z Q d k q t β ε task Xtest C z ∧
        (∀ i c, Windows (C i c) (survives (survives S (blocked M B)) (blocked (remain M B) B'))
          (blockSize d 500) 10) ∧
        ∀ j, ∑ v ∈ blocked M B ∪ blocked (remain M B) B', μ j v ≤ 4/log d^3 * R j := by
  have hsize := (length_estimates hd (by decide : 1 ≤ 47)).2.2
  obtain ⟨B,B',Z,Q,s,C,pos,y,label,sign,hB,hB',ha,hpos,hy,hr'⟩ :=
    rounds_any hd hk hrec he hμ hs hg hr hi hw hf hgroup.injective
      (show 0 < blockSize d 47 by omega) hb hl
  obtain ⟨C',z,ht',hfees,hc'⟩ := hgroup.verified (L := fun i => L i \ moved B) hpos hd hk hc hp hm ht hz
    Xtest (Test Z) (htest Z Q) hB.survives ha hy hr'
  refine ⟨B,B',Z,Q,C',z,hB,hB',ha,ht',hfees,hc',?_,?_⟩
  · intro i c
    have hh : C' i c ≤ L i := ((hc'.children i).sub c).trans (sdiff_le.trans sdiff_le)
    rw [survives_union]
    exact ((hw i).subset hh).two (hh.trans (hs i))
      (length_estimates hd (by decide : 1 ≤ 500)).2.2 (both_recent hB.ball hB'.ball)
  · intro j
    have hdis : Disjoint (blocked M B) (blocked (remain M B) B') :=
      hB'.fresh.mono_left subset_union_right
    rw [sum_union hdis]
    refine le_trans (add_le_add (hB.loss j) (hB'.loss j)) ?_
    exact le_of_eq (by ring)

end LinearArboricity.Terminal.Project
