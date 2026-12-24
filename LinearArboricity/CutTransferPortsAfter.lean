import LinearArboricity.CutTransferEven

/-!
The final ports, with explicit label, location, side and original end.
Their multiplicities are the remaining token counts.
-/

open Finset SimpleGraph Real
open scoped Classical

namespace LinearArboricity.Cycles.StageRanks

open Cut Cut.Draw Body LinearArboricity.Scale Payment Nibble Ranks

attribute [local instance 2500] pointDec rankDec

universe u

variable {k : ℕ} {V : Type u} [Fintype V] {I Y : Type u} [Fintype Y]
    {M : SimpleGraph V} {R : I → Fin k → Y → Finset V}
    {T : I → Payment.Task Y k} {i : I} {u v : Y} {c : Fin k} {x : V}
    {d n : ℕ} {q t : ℝ} {a : Fin n → I} {l r : Fin n → Y}

variable {f : V → Bool} {P : Finset (Link V n)}

open Cut.Join

abbrev Port (P : Finset (Link V n)) (R : I → Fin k → Y → Finset V) (c : Fin k) :=
  Σ i v, ↥(leftOver P (R i c v))

def labelOf (P : Finset (Link V n)) (R : I → Fin k → Y → Finset V)
    (c : Fin k) (p : Port P R c) : I := p.1

def siteOf (P : Finset (Link V n)) (R : I → Fin k → Y → Finset V)
    (c : Fin k) (p : Port P R c) : Y := p.2.1

def tokenOf (P : Finset (Link V n)) (R : I → Fin k → Y → Finset V)
    (c : Fin k) (p : Port P R c) : V := p.2.2.val

noncomputable def sideOf (T : I → Payment.Task Y k) (P : Finset (Link V n))
    (R : I → Fin k → Y → Finset V) (c : Fin k) (p : Port P R c) :=
  decide (siteOf P R c p ∈ (T (labelOf P R c p)).A)

omit [Fintype Y] in
lemma Sites.token_inj (b : Sites M R) (P : Finset (Link V n)) (c : Fin k) :
    Function.Injective (tokenOf P R c) := by
  rintro ⟨i,u,x⟩ ⟨j,v,y⟩ he
  have hx : x.val ∈ R i c u := (mem_filter.mp x.property).1
  have hy : y.val ∈ R j c v := (mem_filter.mp y.property).1
  change x.val = y.val at he
  obtain ⟨rfl,_,rfl⟩ := b.unique _ _ _ _ _ _ _ hx (he.symm ▸ hy)
  rw [Subtype.ext he]

variable [Fintype I]

omit [Fintype V] in
lemma copies_eq (P : Finset (Link V n)) (R : I → Fin k → Y → Finset V) (i : I) (c : Fin k)
    (v : Y) :
    (Chosen.copies (labelOf P R) (siteOf P R) i c v).card = (leftOver P (R i c v)).card := by
  symm
  let e (x : V) (hx : x ∈ leftOver P (R i c v)) : Group (labelOf P R) i c :=
    ⟨⟨i,v,x,hx⟩,mem_ports.mpr rfl⟩
  refine card_bij e (fun x hx ↦ mem_filter.mpr ⟨mem_univ _,rfl⟩) (fun x hx y hy he ↦ ?_) ?_
  · exact congrArg (fun p ↦ tokenOf P R c p.val) he
  · rintro ⟨⟨j,u,x⟩,hj⟩ hu
    have h₁ : j = i := mem_ports.mp hj
    have h₂ : u = v := (mem_filter.mp hu).2
    subst j u
    exact ⟨x.val,x.property,rfl⟩

lemma Post.located (b : Post T M R d q t) (P : Finset (Link V n)) (i : I) (c : Fin k) :
    Located (atLabel (labelOf P R) (siteOf P R) i c)
      (groupSide (labelOf P R) (sideOf T P R) i c) (T i).A (T i).B := by
  refine ⟨fun p ↦ ?_,fun p ↦ ?_,fun v ↦ ?_⟩
  · have hh := mem_ports.mp p.property
    simp only [atLabel,groupSide,sideOf,hh,decide_eq_true_eq]
  · have hh := mem_ports.mp p.property
    have hx : tokenOf P R c p ∈ R (labelOf P R c p) c (siteOf P R c p) :=
      (mem_filter.mp p.val.2.2.property).1
    rw [hh] at hx
    have hv := b.support_location i c _ ⟨_,hx⟩
    rw [← (b.data i).union,mem_union] at hv
    simp only [atLabel,groupSide,sideOf,hh,decide_eq_false_iff_not]
    exact ⟨fun he hf ↦ disjoint_left.mp (b.data i).disjoint hf he,hv.resolve_left⟩
  · refine (copies_eq P R i c v).le.trans ?_
    exact (card_filter_le _ _).trans (b.bound _ _ _)

lemma Post.side_count (b : Post T M R d q t) (P : Finset (Link V n)) (i : I) (c : Fin k)
    (w : Bool) :
    (Join.onSide (labelOf P R c) (sideOf T P R c) i w).card =
      ∑ v ∈ (if w then (T i).A else (T i).B), (leftOver P (R i c v)).card := by
  let S := if w then (T i).A else (T i).B
  let e := Chosen.copies (labelOf P R) (siteOf P R) i c
  have hd : (S : Set Y).PairwiseDisjoint e := by
    intro x _ y _ hn
    exact disjoint_left.mpr fun _ hx hy ↦ hn
      ((mem_filter.mp hx).2.symm.trans (mem_filter.mp hy).2)
  have he : S.biUnion e = side (groupSide (labelOf P R) (sideOf T P R) i c) w := by
    ext x
    rw [mem_biUnion,side_mem]
    have hx : siteOf P R c x ∈ S ↔ groupSide (labelOf P R) (sideOf T P R) i c x = w := by
      cases w
      · exact (b.located P i c).right x
      · exact (b.located P i c).left x
    exact ⟨fun ⟨v,hv,hx'⟩ ↦ hx.mp ((mem_filter.mp hx').2.symm ▸ hv),
      fun hu ↦ ⟨_,hx.mpr hu,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩⟩
  have hh := Join.side_count (labelOf P R c) (sideOf T P R c) i w
  rw [← hh]
  change (side (groupSide (labelOf P R) (sideOf T P R) i c) w).card = _
  rw [← he,card_biUnion hd]
  exact sum_congr rfl fun v _ ↦ copies_eq P R i c v

lemma StageMatching.balanced (h : StageMatching T M R d q t a l r f P)
    (b : Post T M R d q t) (c : Fin k)
    (he : ∀ i, ∑ v ∈ (T i).A, (R i c v).card = ∑ v ∈ (T i).B, (R i c v).card) :
    BalancedPorts (labelOf P R c) (sideOf T P R c) := by
  intro i
  rw [b.side_count,b.side_count]
  exact h.equal b i c (he i)

end LinearArboricity.Cycles.StageRanks
