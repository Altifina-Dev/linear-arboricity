import LinearArboricity.WaitingSplitFree

/-! The second transfer is one round for all groups of the stage.
Its overlap bound is independent of the number of groups. -/

open Finset SimpleGraph
open scoped Classical

namespace LinearArboricity.Terminal.Free
open LocalLemma Sequence Trace Directions Transfer Protect

universe u

variable {V : Type u} [Fintype V] {G H M : SimpleGraph V}
    {X : Finset V} {S : Finset (Sym2 V)} {l m N t K d : ℕ}
    {I : Type*} [Fintype I] {μ : I → V → ℝ} {R : I → ℝ}
    {J : Type*} [Fintype J] {L : J → SimpleGraph V}

abbrev Requests (L : J → SimpleGraph V) (m : ℕ) (π : J → Continuation V Bool) (x : J → V → Bool) :=
  Σ j, Codes m (long (G := L j) (π j) (x j) m)

omit [Fintype V] in
lemma contains_edge {P : Sequence G} {e : ↥S} (h : e ∈ eligibleEnds S P) :
    e.val ∈ G.edgeSet := by
  obtain ⟨k,hk,h⟩ := (mem_filter.mp h).2
  rw [← h]
  exact P.adj k hk

theorem batch {π : J → Continuation V Bool} {x : J → V → Bool}
    (hd : ∀ i j, ∀ e ∈ (L i).edgeSet, e ∈ (L j).edgeSet → i = j)
    (hu : (m:ℝ) ≤ scale d ^ 12) (hk : 2*m ≤ d^K)
    (hl : ∀ j, ∀ P : Sequence (L j), P.len = m → P.passage (π j) (x j) →
      scale d ^ 12 / 20 ≤ (eligibleEnds S P).card) :
    Trails (fun i : Requests L m π x => eligibleEnds S (rep i.2)) K d := by
  refine ⟨fun i => (trail_tests hu hk (hl i.1)).long i.2,
    fun i => (trail_tests hu hk (hl i.1)).upper i.2,?_⟩
  intro e
  by_cases he : ∃ j, e.val ∈ (L j).edgeSet
  · obtain ⟨j,hj⟩ := he
    refine le_trans (card_le_card ?_) (card_image_le (f := Sigma.mk j) |>.trans
      ((trail_tests hu hk (hl j)).overlap e))
    rintro ⟨i,a⟩ h
    have hh := (mem_filter.mp h).2
    have hn : i = j := hd i j _ (contains_edge hh) hj
    subst i
    exact mem_image.mpr ⟨a,mem_filter.mpr ⟨mem_univ _,hh⟩,rfl⟩
  · refine (card_eq_zero.mpr (eq_empty_of_forall_notMem ?_)).le.trans (Nat.zero_le _)
    intro i hi
    exact he ⟨i.1,contains_edge (mem_filter.mp hi).2⟩

theorem break_many {Q : Type*} [Fintype Q] {A : Q → Finset ↥S}
    (hd : Transfer.Large K d) (r : Transfer.Receiver G H M X)
    (h : Transfer.Eligible G M S d) (t : Trails A K d) (hm : Measures μ R K d) :
    ∃ B, Transfer.Receiver G (enlarge H M B) (remain M B) (X ∪ blocked M B) ∧
      Disjoint X (blocked M B) ∧ (∀ j, ∑ v ∈ blocked M B, μ j v ≤ 2/Real.log d^3 * R j) ∧
      (∀ i, ∃ e ∈ B, e ∈ A i) ∧
      (∀ v, (moved B).degree v ≤ 1) ∧ (∀ v, degIn G (blocked M B) v ≤ 4) ∧
      (∀ x, (Body.ball G x 2000 ∩ blocked M B).card ≤ 4) := by
  obtain ⟨_,B,_,a,hb,hh,hl,hu⟩ := exists_transfer hd r h (t.tests hd) hm
  have hs : M ≤ G := le_sup_right.trans r.sub
  refine ⟨B,hb,hh,hl,?_,a.moved_degree h,a.neighbors h hs le_rfl,a.ball (by decide) h hs⟩
  intro i
  obtain ⟨e,he,hp⟩ := hu i
  exact ⟨e,he,positive_test hp⟩

theorem split_all (hd : Transfer.Large K d) (hrec : Transfer.Receiver G H M X)
    (he : Transfer.Eligible G M S d) (hμ : Measures μ R K d)
    (hg : ∀ j, Girth (L j) (17*l)) (hdeg : ∀ j v, (L j).degree v ≤ 4)
    (hdis : ∀ i j, ∀ e ∈ (L i).edgeSet, e ∈ (L j).edgeSet → i = j)
    (hl : 2 < l) (ht : 0 < t) (ht' : 3*t < l) (hm : 0 < m)
    (hu : (1/2 : ℝ)^(4*l) + m*((2*(m*((m+1)*(4 : ℝ)))*5^l)*(1/2)^(4*l)) ≤ 1/4)
    (budget : cost N (2*m) t + N * cost N (2*m) t ≤ 1/4)
    (hsize : (m:ℝ) ≤ scale d ^ 12) (hk : 2*m ≤ d^K)
    (hclean : ∀ j, ∀ P : Sequence (L j), P.len = m → P.atV 0 ≠ P.atV P.len →
      scale d ^ 12 / 20 ≤ (eligibleEnds S P).card) :
    ∃ (B : Finset ↥S) (C : J → Bool → SimpleGraph V),
      Transfer.Receiver G (enlarge H M B) (remain M B) (X ∪ blocked M B) ∧
      Disjoint X (blocked M B) ∧ (∀ j, ∑ v ∈ blocked M B, μ j v ≤ 2/Real.log d^3 * R j) ∧
      (∀ v, (moved B).degree v ≤ 1) ∧ (∀ v, degIn G (blocked M B) v ≤ 4) ∧
      (∀ x, (Body.ball G x 2000 ∩ blocked M B).card ≤ 4) ∧
      ∀ j, Children (L j \ moved B) N (C j) := by
  choose s hs using fun j => balanced (hdeg j)
  let W := fun j => Classical.choice (slots (hs j))
  choose y hc using fun j => Free.choose (W j) (hg j) (by omega) (hdeg j) hu
  let π := fun j => (W j).rule le_rfl
  have hh (j) (P : Sequence (L j)) (hp : P.len = m) (hx : P.passage (π j) (y j)) :
      scale d ^ 12 / 20 ≤ (eligibleEnds S P).card :=
    hclean j P hp ((hc j).open_ends hx (by omega) hp.le)
  obtain ⟨B,hb,hb',hs',hbreak,hh',hv,hball⟩ := break_many hd hrec he (batch hdis hsize hk hh) hμ
  have hC (j) : ∃ C, Children (L j \ moved B) N C := by
    have hsub : L j \ moved B ≤ L j := sdiff_le
    have hn := Sequence.removed (π := π j) (x := y j) (m := m) hsub B (gone he _ B)
      (fun i => hbreak ⟨j,i⟩)
    have hr := restricted (W j) hsub (hc j).avoids (hc j).girth
    have hstop (P : Sequence (L j \ moved B)) (hp : P.len = m) :
        ¬ P.passage ((W j).rule hsub) (y j) := fun hx => hn P hp (larger_pass (W j) hsub hx)
    exact make_children (W j) hsub (hg j) hl ht ht' hm hr hstop budget
  choose C hC using hC
  exact ⟨B,C,hb,hb',hs',hh',hv,hball,hC⟩

end LinearArboricity.Terminal.Free
