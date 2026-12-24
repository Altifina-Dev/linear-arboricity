import LinearArboricity.WaitingPairChoice
import LinearArboricity.WaitingBalanced

/-! Composition for a cost-two group without tags, including the
receiver update and the loss bound on every protected measure. -/

open Finset SimpleGraph
open scoped Classical

namespace LinearArboricity.Terminal.Free
open LocalLemma Sampling Sequence Trace Directions Transfer Protect

universe u

variable {V : Type u} [Fintype V] {G H M J : SimpleGraph V} {s : Sym2 V → Bool}
    {X : Finset V} {S : Finset (Sym2 V)} {l m N t K d : ℕ}
    {I : Type*} [Fintype I] {μ : I → V → ℝ} {R : I → ℝ}

lemma gone (h : Transfer.Eligible G M S d) (J : SimpleGraph V) (B : Finset ↥S)
    (e : ↥S) (he : e ∈ B) : e.val ∉ (J \ moved B).edgeSet := by
  obtain ⟨u,v,hh⟩ := show ∃ u v, e.val = s(u,v) from by
    induction e.val using Sym2.inductionOn with
    | _ u v => exact ⟨u,v,rfl⟩
  rw [hh]
  intro ha
  exact ha.2 ((moved_adj h).mpr ⟨e,he,hh⟩)

theorem split (hd : Transfer.Large K d) (hrec : Transfer.Receiver G H M X)
    (he : Transfer.Eligible G M S d) (hμ : Measures μ R K d)
    (hg : Girth J (17*l)) (hdeg : ∀ v, J.degree v ≤ 4)
    (hl : 2 < l) (ht : 0 < t) (ht' : 3*t < l) (hm : 0 < m)
    (hu : (1/2 : ℝ)^(4*l) + m*((2*(m*((m+1)*(4 : ℝ)))*5^l)*(1/2)^(4*l)) ≤ 1/4)
    (budget : cost N (2*m) t + N * cost N (2*m) t ≤ 1/4)
    (hsize : (m:ℝ) ≤ scale d ^ 12) (hk : 2*m ≤ d^K)
    (hclean : ∀ P : Sequence J, P.len = m → P.atV 0 ≠ P.atV P.len →
      scale d ^ 12 / 20 ≤ (eligibleEnds S P).card) :
    ∃ (B : Finset ↥S) (C : Bool → SimpleGraph V), Transfer.Receiver G (enlarge H M B) (remain M B) (X ∪ blocked M B) ∧
      Disjoint X (blocked M B) ∧ (∀ j, ∑ v ∈ blocked M B, μ j v ≤ 2/Real.log d^3 * R j) ∧
      (∀ v, (moved B).degree v ≤ 1) ∧ (∀ v, degIn G (blocked M B) v ≤ 4) ∧
      Children (J \ moved B) N C := by
  obtain ⟨s,hbal⟩ := balanced hdeg
  obtain ⟨W⟩ := slots hbal
  obtain ⟨y,hc⟩ := Free.choose W hg (by omega) hdeg hu
  have hh (P : Sequence J) (hp : P.len = m) (hx : P.passage (W.rule le_rfl) y) :
      scale d ^ 12 / 20 ≤ (eligibleEnds S P).card :=
    hclean P hp (hc.open_ends hx (by omega) hp.le)
  obtain ⟨B,hb,hb',hs,hbreak,hh',hv⟩ := break_trails hd hrec he (trail_tests hsize hk hh) hμ
  have hsub : J \ moved B ≤ J := sdiff_le
  have hn := Sequence.removed (π := W.rule le_rfl) (x := y) hsub B (gone he _ B) hbreak
  have hr := restricted W hsub hc.avoids hc.girth
  have hstop (P : Sequence (J \ moved B)) (hp : P.len = m) :
      ¬ P.passage (W.rule hsub) y := fun hx => hn P hp (larger_pass W hsub hx)
  obtain ⟨C,hC⟩ := make_children W hsub hg hl ht ht' hm hr hstop budget
  exact ⟨B,C,hb,hb',hs,hh',hv,hC⟩

end LinearArboricity.Terminal.Free
