import LinearArboricity.WaitingScoreHistory

/-! The last split, with the sample, charge and level tests imposed
simultaneously. The tag and edge positions enter through their
prescribed locations and the two capacities per activated vertex. -/

open Real Finset SimpleGraph
open scoped Classical

namespace LinearArboricity.Terminal.Project
open Transfer Protect Sequence Directions Trace Links Signs Free.Slots Fragments TagTest Scores

universe u

variable {V A J W : Type u} {I Y : Type*} [Fintype W] [Fintype V] [Fintype I]
    [Fintype A] [Fintype J] [Fintype Y]
    {G H M : SimpleGraph V} {L : W → SimpleGraph V} {T : Finset (W × V)}
    {X : Finset V} {d K k : ℕ} {S : Finset (Sym2 V)}
    {μ : Y → V → ℝ} {R : Y → ℝ}
    {p : W × V → W × V → Bool} {sample : A → Finset ↥T}


variable {tags : J → W → V → Finset I} {place : I → (W × V) × Bool} {f : I → Bool}
    {blocks : A → ↥T → Finset I} {U₀ : A → Finset J}
    {q t : ℝ} {task : J → Payment.Task V k}

theorem finalize [Nonempty J] [Nonempty W] [Nonempty V]
    (hd : Transfer.Large K d) (hk : r0*12+6 ≤ K)
    (hrec : Transfer.Receiver G H M X)
    (he : Transfer.Eligible G M S d) (hμ : Measures μ R K d)
    (hs : ∀ i, L i ≤ G) (hg : ∀ i, Girth (L i) (blockSize d 1000))
    (hr : Sparse (sheets L) T (blockSize d 500))
    (hi : ∀ i j, ∀ e ∈ (L i).edgeSet, e ∈ (L j).edgeSet → i = j)
    (hw : ∀ i, Windows (L i) S (blockSize d 500) 5)
    (hf : (prepare tags (isLarge task d) place f).FitsIn (sheets L) T p)
    (ht : Room tags task 2) (hu : Distinct tags)
    (hplace : ∀ j i v a, a ∈ tags j i v → (place a).1 = (i,v))
    (hb : Samples (prepare tags (isLarge task d) place f) tags sample blocks U₀ d)
    (order : W × Bool ≃ Fin k) (hp : 0 < (k : ℝ))
    (hm : (K:ℝ) ≤ Scale.L2 d ^ 2000)
    (hz : Subjects task d q t) (Xtest : Finset V) :
    ∃ (B : Finset ↥S) (B' : Finset ↥(survives S (blocked M B))) (Z : Finset (W × V))
      (Q : Finset (Option (J × W))) (C : W → Bool → SimpleGraph V) (z : I → Bool),
        Transferred G H M X S μ R d B ∧
        Transferred G (enlarge H M B) (remain M B) (X ∪ blocked M B)
          (survives S (blocked M B)) μ R d B' ∧
        Awards T (points (prepare tags (isLarge task d) place f) blocks) sample
          (Prod.fst : J × W → J) (activation d) (unit d ^ 90) Z Q ∧
        Scores.OK (Outlet.read sample Z blocks) (fun _ => Outlet.pointsAt
          (prepare tags (isLarge task d) place f)) (fun _ => (d:ℝ)^(0.9:ℝ)) z ∧
        Result (fun i => (L i \ moved B) \ moved B') (prepare tags (isLarge task d) place f)
          tags p Prod.fst (inflated W (blockSize d 47) d k (nominal task d))
          Z Q d k q t (activation d) (unit d ^ 90) task Xtest C z ∧
        (∀ c v, (C (order.symm c).1 (order.symm c).2).degree v +
          ∑ j, (retag task tags order z j).tag c v ≤ 2) ∧
        (∀ s C₀, History task tags f d s C₀ → ∀ j, (retag task tags order z j).Charges d s C₀) ∧
        (∀ i c, Windows (C i c) (survives (survives S (blocked M B)) (blocked (remain M B) B'))
          (blockSize d 500) 10) ∧
        ∀ j, ∑ v ∈ blocked M B ∪ blocked (remain M B) B', μ j v ≤ 4/log d^3 * R j := by
  have hn := Fintype.card_congr order
  rw [Fintype.card_prod,Fintype.card_bool,Fintype.card_fin] at hn
  have hc : Fintype.card W * (2:ℝ) = k := by exact_mod_cast hn
  have hwk : Fintype.card W ≤ k := by omega
  have hwd : Fintype.card W ≤ d := hwk.trans hz.stage
  have hl := limits_of_room hd hk ht hz hu hwk place f
  have hg' := prepare_groups hu hplace ht.fits (isLarge task d) f
  have hb' := hb.keep hd hwd hf
  have hs' := hb.checked hd hwd hf hu ht f
  obtain ⟨B,B',Z,Q,C,z,hB,hB',ha,htest,hfees,hresult,hw',hμ'⟩ :=
    terminal_costs hd hk hrec he hμ hs hg hr hi hw hf hb' hl hg' hc hp hm ht.tags hz Xtest hs'
  refine ⟨B,B',Z,Q,C,z,hB,hB',ha,Passed.scores htest,hresult,hresult.fits hg' order,?_,hw',hμ'⟩
  exact fun _ _ hh => hh.charges hd hu hz hwd hc hfees htest order

end LinearArboricity.Terminal.Project
