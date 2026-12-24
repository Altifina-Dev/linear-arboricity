import LinearArboricity.PrimeRound
import LinearArboricity.WaitingFreeTerminal

/-! Cost two in the primed case with both generations of protected sets. -/

open Finset SimpleGraph
open scoped Classical

namespace LinearArboricity.Terminal.Free
open Payment LocalLemma Sequence Trace Directions Transfer Protect

universe u

variable {V : Type u} [Fintype V] {G H M : SimpleGraph V}
    {A' : Finset (Finset V)} {r : ℕ}
    {X : Finset V} {S : Finset (Sym2 V)} {l m N t K d : ℕ}
    {I : Type*} [Fintype I] {μ : I → V → ℝ} {R : I → ℝ}
    {J : Type u} [Fintype J] {L : J → SimpleGraph V}

theorem break_many_prime (hr : Transfer.Large 6 r) (hle : d ≤ r) (hw' : Watch r 6 A')
    {Q : Type u} [Fintype Q] {A : Q → Finset ↥S}
    (hd : Transfer.Large K d) (r' : Transfer.Receiver G H M X)
    (h : Transfer.Eligible G M S d) (t : Trails A K d) (hm : Measures μ R K d) :
    ∃ B, Transfer.Receiver G (enlarge H M B) (remain M B) (X ∪ blocked M B) ∧
      Disjoint X (blocked M B) ∧ (∀ j, ∑ v ∈ blocked M B, μ j v ≤ 2/Real.log d^3 * R j) ∧
      Loss X (X ∪ blocked M B) A' (1/Real.log d^3) ∧
      (∀ i, ∃ e ∈ B, e ∈ A i) ∧
      (∀ v, (moved B).degree v ≤ 1) ∧ (∀ v, degIn G (blocked M B) v ≤ 4) ∧
      (∀ x, (Body.ball G x 2000 ∩ blocked M B).card ≤ 4) := by
  obtain ⟨_,B,_,a,hb,hh,hl,hu,ho⟩ := transfer_prime hr hle hw' hd r' h (t.tests hd) hm
  have hs : M ≤ G := le_sup_right.trans r'.sub
  refine ⟨B,hb,hh,hl,ho,?_,a.moved_degree h,a.neighbors h hs le_rfl,a.ball (by decide) h hs⟩
  intro i
  obtain ⟨e,he,hp⟩ := hu i
  exact ⟨e,he,positive_test hp⟩

theorem split_all_prime (hr : Transfer.Large 6 r) (hle : d ≤ r) (hw' : Watch r 6 A')
    (hd : Transfer.Large K d) (hrec : Transfer.Receiver G H M X)
    (he : Transfer.Eligible G M S d) (hμ : Measures μ R K d)
    (hg : ∀ j, Girth (L j) (17*l)) (hdeg : ∀ j v, (L j).degree v ≤ 4)
    (hdis : ∀ i j, ∀ e ∈ (L i).edgeSet, e ∈ (L j).edgeSet → i = j)
    (hl : 2 < l) (ht : 0 < t) (ht' : 3*t < l) (hm : 0 < m)
    (hu : (1/2 : ℝ)^(4*l) + m*((2*(m*((m+1)*(4 : ℝ)))*5^l)*(1/2)^(4*l)) ≤ 1/4)
    (budget : cost N (2*m) t + N * cost N (2*m) t ≤ 1/4)
    (hsize : (m:ℝ) ≤ Transfer.scale d ^ 12) (hk : 2*m ≤ d^K)
    (hclean : ∀ j, ∀ P : Sequence (L j), P.len = m → P.atV 0 ≠ P.atV P.len →
      Transfer.scale d ^ 12 / 20 ≤ (eligibleEnds S P).card) :
    ∃ (B : Finset ↥S) (C : J → Bool → SimpleGraph V),
      Transfer.Receiver G (enlarge H M B) (remain M B) (X ∪ blocked M B) ∧
      Disjoint X (blocked M B) ∧ (∀ j, ∑ v ∈ blocked M B, μ j v ≤ 2/Real.log d^3 * R j) ∧
      Loss X (X ∪ blocked M B) A' (1/Real.log d^3) ∧
      (∀ v, (moved B).degree v ≤ 1) ∧ (∀ v, degIn G (blocked M B) v ≤ 4) ∧
      (∀ x, (Body.ball G x 2000 ∩ blocked M B).card ≤ 4) ∧
      ∀ j, Children (L j \ moved B) N (C j) := by
  choose s hs using fun j => balanced (hdeg j)
  let W := fun j => Classical.choice (slots (hs j))
  choose y hc using fun j => Free.choose (W j) (hg j) (by omega) (hdeg j) hu
  let π := fun j => (W j).rule le_rfl
  have hh (j) (P : Sequence (L j)) (hp : P.len = m) (hx : P.passage (π j) (y j)) :
      Transfer.scale d ^ 12 / 20 ≤ (eligibleEnds S P).card :=
    hclean j P hp ((hc j).open_ends hx (by omega) hp.le)
  obtain ⟨B,hb,hb',hs',ho,hbreak,hh',hv,hball⟩ :=
    break_many_prime hr hle hw' hd hrec he (batch hdis hsize hk hh) hμ
  have hC (j) : ∃ C, Children (L j \ moved B) N C := by
    have hsub : L j \ moved B ≤ L j := sdiff_le
    have hn := Sequence.removed (π := π j) (x := y j) (m := m) hsub B (gone he _ B)
      (fun i => hbreak ⟨j,i⟩)
    have hr := restricted (W j) hsub (hc j).avoids (hc j).girth
    have hstop (P : Sequence (L j \ moved B)) (hp : P.len = m) :
        ¬ P.passage ((W j).rule hsub) (y j) := fun hx => hn P hp (larger_pass (W j) hsub hx)
    exact make_children (W j) hsub (hg j) hl ht ht' hm hr hstop budget
  choose C hC using hC
  exact ⟨B,C,hb,hb',hs',ho,hh',hv,hball,hC⟩

theorem terminal_prime (hr : Transfer.Large 6 r) (hle : d ≤ r) (hw' : Watch r 6 A')
    (hd : Transfer.Large K d) (hk : r0*12+1 ≤ K)
    (hrec : Transfer.Receiver G H M X)
    (he : Transfer.Eligible G M S d) (hμ : Measures μ R K d)
    (hs : ∀ j, L j ≤ G)
    (hg : ∀ j, Girth (L j) (girth d)) (hdeg : ∀ j v, (L j).degree v ≤ 4)
    (hdis : ∀ i j, ∀ e ∈ (L i).edgeSet, e ∈ (L j).edgeSet → i = j)
    (hw : ∀ j, Windows (L j) S (window d) 5) :
    ∃ (B : Finset ↥S) (C : J → Bool → SimpleGraph V),
      Transfer.Receiver G (enlarge H M B) (remain M B) (X ∪ blocked M B) ∧
      Disjoint X (blocked M B) ∧ (∀ j, ∑ v ∈ blocked M B, μ j v ≤ 2/Real.log d^3 * R j) ∧
      Loss X (X ∪ blocked M B) A' (1/Real.log d^3) ∧
      (∀ v, (moved B).degree v ≤ 1) ∧ (∀ v, degIn G (blocked M B) v ≤ 4) ∧
      (∀ x, (Body.ball G x 2000 ∩ blocked M B).card ≤ 4) ∧
      Transfer.Eligible G (remain M B) (survives S (blocked M B)) d ∧
      (∀ j, Children (L j \ moved B) (target d) (C j)) ∧
      ∀ j b, Windows (C j b) (survives S (blocked M B)) (window d) 10 := by
  obtain ⟨hl,_,h17,ht',hz⟩ := window_le hd
  obtain ⟨m,hm,hm',hm''⟩ := lengths hd hk
  have hg' (j) : Girth (L j) (17*window d) := fun v p hp => h17.trans_lt (hg j v p hp)
  have ht : 0 < ⌈(Real.log d)^3⌉₊ := Nat.ceil_pos.mpr (pow_pos hd.pos _)
  have hu := passage_budget hd (by omega) hm' hz
  have hb := trace_budget hd (target_le hd hk) hm' (Nat.le_ceil _)
  have hclean := fun j => (hw j).weaken.enough (by omega) hm hm''
  obtain ⟨B,C,hb,hb',hs',ho,hh',hv,hball,hC⟩ :=
    split_all_prime hr hle hw' hd hrec he hμ hg' hdeg hdis (by omega) ht ht' (by omega) hu hb hm''.le
      (by omega) hclean
  refine ⟨B,C,hb,hb',hs',ho,hh',hv,hball,remaining he hb,hC,?_⟩
  intro j b
  have hsub : C j b ≤ L j := ((hC j).sub b).trans sdiff_le
  exact ((hw j).subset hsub).after (hsub.trans (hs j)) hl hball

end LinearArboricity.Terminal.Free
