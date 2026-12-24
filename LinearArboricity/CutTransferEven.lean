import LinearArboricity.CutTransferExtras

/-!
Every matched pair in a color uses one token on each side of the same
expander. Hence the final ports have equal totals on those sides.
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

variable {y : V}

noncomputable def taken (P : Finset (Link V n)) (S : Finset V) :=
  S.filter fun x ↦ Sum.inr x ∈ P.biUnion vertices

lemma StageMatching.link_used (h : StageMatching T M R d q t a l r f P) :
    Sum.inr x ∈ P.biUnion vertices ↔ ∃ y, (links P).Adj x y := by
  constructor
  · intro hx
    obtain ⟨⟨j,e⟩,he,hx⟩ := mem_biUnion.mp hx
    induction e using Sym2.inductionOn with
    | _ y z =>
      have hh : (links P).Adj y z := (links_mem h.subset _).mpr ⟨j,he⟩
      rcases Sym2.mem_iff.mp (path_mem.mp hx) with rfl | rfl
      · exact ⟨_,hh⟩
      · exact ⟨_,hh.symm⟩
  · rintro ⟨y,hy⟩
    obtain ⟨j,hj⟩ := (links_mem h.subset s(x,y)).mp hy
    exact mem_biUnion.mpr ⟨_,hj,path_mem.mpr (Sym2.mem_mk_left _ _)⟩

lemma StageMatching.link_site (h : StageMatching T M R d q t a l r f P)
    (b : Post T M R d q t) (hx : x ∈ R i c u) (he : (links P).Adj x y) :
    ∃ v, y ∈ R i c v ∧ (T i).J.Adj u v := by
  obtain ⟨j,hj⟩ := (links_mem h.subset s(x,y)).mp he
  have hh : (retain (candidate M R a l r) f j).Adj x y := mem_triples.mp (h.subset hj)
  have ha := (b.data (a j)).free (h.adj j).1
  rcases hh.1.2.2 with ⟨e,h₁,h₂⟩ | ⟨e,h₂,h₁⟩
  · obtain ⟨rfl,rfl,rfl⟩ := b.unique _ _ _ _ _ _ _ h₁ hx
    exact ⟨_,h₂,ha⟩
  · obtain ⟨rfl,rfl,rfl⟩ := b.unique _ _ _ _ _ _ _ h₁ hx
    exact ⟨_,h₂,ha.symm⟩

lemma StageMatching.link_scalar (h : StageMatching T M R d q t a l r f P)
    (b : Post T M R d q t) (i : I) (c : Fin k) (A B : Finset Y)
    (ha : ∀ u ∈ A, ∀ v, (T i).J.Adj u v → v ∈ B) :
    (taken P (A.biUnion (R i c))).card ≤ (taken P (B.biUnion (R i c))).card := by
  let S := taken P (A.biUnion (R i c))
  let Z := taken P (B.biUnion (R i c))
  have hh (x : V) (hx : x ∈ S) : ∃ y ∈ Z, (links P).Adj x y := by
    obtain ⟨hl,hr⟩ := mem_filter.mp hx
    obtain ⟨u,hu,hx'⟩ := mem_biUnion.mp hl
    obtain ⟨y,hy⟩ := h.link_used.mp hr
    obtain ⟨v,hv,he⟩ := h.link_site b hx' hy
    exact ⟨y,mem_filter.mpr ⟨mem_biUnion.mpr ⟨v,ha u hu v he,hv⟩,
      h.link_used.mpr ⟨x,hy.symm⟩⟩,hy⟩
  choose g hg he using hh
  let w : S → Z := fun x ↦ ⟨g x x.property,hg _ _⟩
  have hw : Function.Injective w := by
    intro x y heq
    have hl := (he x x.property).symm
    have hr := (he y y.property).symm
    have hh : g y y.property = g x x.property := congrArg Subtype.val heq.symm
    rw [hh] at hr
    have hd := links_degree h.subset h.matching (g x x.property)
    rw [← card_neighborFinset_eq_degree] at hd
    exact Subtype.ext (card_le_one_iff.mp hd ((mem_neighborFinset _ _ _).mpr hl)
      ((mem_neighborFinset _ _ _).mpr hr))
  simpa only [Fintype.card_coe] using Fintype.card_le_of_injective w hw

omit [Fintype Y] in
lemma Sites.site_count (b : Sites M R) (i : I) (c : Fin k) (A : Finset Y) :
    (A.biUnion (R i c)).card = ∑ v ∈ A, (R i c v).card := by
  refine card_biUnion (fun _ _ _ _ hn ↦ disjoint_left.mpr ?_)
  exact fun _ hx hy ↦ hn (b.unique _ _ _ _ _ _ _ hx hy).2.2

omit [Fintype Y] in
lemma Sites.split_site (b : Sites M R) (P : Finset (Link V n)) (i : I) (c : Fin k) (A : Finset Y) :
    (taken P (A.biUnion (R i c))).card + (∑ v ∈ A, (leftOver P (R i c v)).card) =
      ∑ v ∈ A, (R i c v).card := by
  have hd : (A : Set Y).PairwiseDisjoint (fun v ↦ leftOver P (R i c v)) := by
    intro _ _ _ _ hn
    exact disjoint_left.mpr fun _ hx hy ↦
      hn (b.unique _ _ _ _ _ _ _ (mem_filter.mp hx).1 (mem_filter.mp hy).1).2.2
  have he : A.biUnion (fun v ↦ leftOver P (R i c v)) = leftOver P (A.biUnion (R i c)) := by
    ext x
    simp only [mem_biUnion,leftOver,mem_filter]
    grind
  rw [← b.site_count,← card_biUnion hd,he]
  exact filter_card_add_filter_neg_card_eq_card (fun x ↦ Sum.inr x ∈ P.biUnion vertices)

lemma StageMatching.equal (h : StageMatching T M R d q t a l r f P)
    (b : Post T M R d q t) (i : I) (c : Fin k)
    (he : ∑ v ∈ (T i).A, (R i c v).card = ∑ v ∈ (T i).B, (R i c v).card) :
    ∑ v ∈ (T i).A, (leftOver P (R i c v)).card =
      ∑ v ∈ (T i).B, (leftOver P (R i c v)).card := by
  have hh := b.data i
  have hl := h.link_scalar b i c (T i).A (T i).B (by
    intro u hu v hv
    have h₀ : v ∈ verts (T i).J := mem_verts.mpr ⟨u,hv.symm⟩
    rw [← hh.union] at h₀
    exact (mem_union.mp h₀).resolve_left ((hh.sides u v hv).mp hu))
  have hr := h.link_scalar b i c (T i).B (T i).A (fun u hu v hv ↦
    (hh.sides v u hv.symm).mpr fun h₀ ↦ disjoint_left.mp hh.disjoint h₀ hu)
  have ha := b.split_site P i c (T i).A
  have hb := b.split_site P i c (T i).B
  omega

end LinearArboricity.Cycles.StageRanks
