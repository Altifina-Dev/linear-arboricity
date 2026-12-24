import LinearArboricity.PrimeHit
import LinearArboricity.PrimeDemand

/-! Disjoint edge tests for the components at a level of requests. -/

open Finset SimpleGraph Real
open scoped Classical

namespace LinearArboricity.Payment.Prime

open Separation

universe u

variable {V : Type u} [Fintype V] {I : Type u} [Fintype I] {d p k r l m n z : ℕ}
    {G H L M T U : SimpleGraph V} {X Y : Finset V}
    {A : Finset (Finset V)} {a : V → V → ℕ}
    {μ : I → V → ℝ} {N : I → ℝ} {K η s : ℝ} {o : V → V → Bool}
    {J : Type u} [Fintype J] {F : J → SimpleGraph V} {R : J → V → Finset V}

abbrev Site (F : J → SimpleGraph V) (R : J → V → Finset V) (k : ℕ) :=
  Σ i : J, { W : Finset V // Minimal (F i) (R i) k W }

noncomputable def test (F : J → SimpleGraph V) (R : J → V → Finset V) (k : ℕ)
    (Y : Finset V) (s : Site F R k) := candidates (F s.1) s.2.val Y

lemma test_sub (Y : Finset V) (i : Site F R n) : test F R n Y i ⊆ clean F Y := by
  intro e he
  obtain ⟨x,y,rfl⟩ : ∃ x y, e = s(x,y) := Sym2.inductionOn e fun x y => ⟨x,y,rfl⟩
  have ha : (Cycles.keep (F i.1) (· ∈ i.2.val \ Y)).Adj x y := mem_edgeFinset.mp he
  exact clean_here F Y i.1 _ _ ha.1 (mem_sdiff.mp ha.2.1).2 (mem_sdiff.mp ha.2.2).2

lemma Books.tests_disjoint (b : Books G H L M X A μ N s T U Y F)
    (h : Input G H L M X A μ N d p k η a)
    (i j : Site F R n) (e : Sym2 V) (hi : e ∈ test F R n Y i)
    (hj : e ∈ test F R n Y j) : i = j := by
  obtain ⟨x,y,rfl⟩ : ∃ x y, e = s(x,y) := Sym2.inductionOn e fun x y => ⟨x,y,rfl⟩
  obtain ⟨i,S,hS⟩ := i
  obtain ⟨j,W,hW⟩ := j
  have ha : (Cycles.keep (F i) (· ∈ S \ Y)).Adj x y := mem_edgeFinset.mp hi
  have hb : (Cycles.keep (F j) (· ∈ W \ Y)).Adj x y := mem_edgeFinset.mp hj
  have he := b.unique h i j s(x,y) ha.1 hb.1
  subst j
  have hh := hS.unique hW (mem_sdiff.mp ha.2.1).1 (mem_sdiff.mp hb.2.1).1
  subst W
  rfl

theorem Books.strike (b : Books G H L M X A μ N s T U Y F)
    (h : Input G H L M X A μ N d p k η a)
    (hd : Transfer.Large 6 d) (hp : Transfer.Large r p) (hr : 6 ≤ r)
    (hh : ∀ i W, Tight (F i) (R i) n W →
      (p^Transfer.r0)^12 ≤ (candidates (F i) W Y).card) :
    ∃ B : Finset ↥(clean F Y), Transfer.Receiver G (Transfer.enlarge T U B)
      (Transfer.remain U B) (Y ∪ Transfer.blocked U B) ∧
      (∀ j, ∑ v ∈ Transfer.blocked U B, μ j v ≤ 2/log p^3 * N j) ∧
      Loss Y (Y ∪ Transfer.blocked U B) A (1/log p^3) ∧
      Recent G (Transfer.blocked U B) 1 ∧
      ∀ i W, Minimal (F i) (R i) n W →
        ∃ e ∈ candidates (F i) W Y, e ∉ (F i \ Transfer.moved B).edgeSet := by
  have he := b.eligible h
  obtain ⟨B,hb,_,hμ,ho,hb',_,_,hh'⟩ := hit_components_prime hd h.scale h.previous hp
    b.receiver he (h.promote hp hr) (A := test F R n Y) (test_sub Y)
      (fun i => hh _ _ i.2.property.1) (b.tests_disjoint h)
  refine ⟨B,hb,hμ,ho,hh',?_⟩
  intro i W hW
  obtain ⟨e,hi,hj⟩ := hb' ⟨i,W,hW⟩
  refine ⟨e.val,hj,?_⟩
  rw [edgeSet_sdiff,Set.mem_diff]
  exact fun hv => hv.2 ((Books.moved_iff he _).mpr ⟨e,hi,rfl⟩)

end LinearArboricity.Payment.Prime
