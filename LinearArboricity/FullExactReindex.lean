import LinearArboricity.FullExactMatching
import LinearArboricity.CutTransferUnused

/-! Extending an enumeration of allowed labels into one containing
additional unused labels. Relabelling preserves the matching, the paths
and exactly the same marked and unmatched ends. -/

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

variable {Q : I → SimpleGraph Y}

variable {E : I → SimpleGraph Y} {m : ℕ} {a' : Fin m → I} {l' r' : Fin m → Y}
    {f : V → Bool} {P : Finset (Link V n)} {g : Fin n → Fin m}

structure Reindex (a : Fin n → I) (l r : Fin n → Y) (a' : Fin m → I) (l' r' : Fin m → Y)
    (g : Fin n → Fin m) : Prop where
  inj : Function.Injective g
  group : ∀ j, a' (g j) = a j
  ends : ∀ j, s(l' (g j),r' (g j)) = s(l j,r j)

omit [Fintype Y] in
lemma Lists.reindex (h : Lists Q a l r) (h' : Lists E a' l' r') (hs : ∀ i, Q i ≤ E i) :
    ∃ g, Reindex a l r a' l' r' g := by
  choose g h₁ h₂ using fun j => h'.full _ _ _ (hs _ (h.adj j))
  refine ⟨g,fun i j he => h.unique _ _ ?_ ?_,h₁,h₂⟩
  · rw [← h₁ i,he,h₁]
  · rw [← h₂ i,he,h₂]

omit [Fintype V] [Fintype Y] in
lemma Reindex.candidates (h : Reindex a l r a' l' r' g) (M : SimpleGraph V)
    (R : I → Fin k → Y → Finset V) (j : Fin n) :
    candidate M R a' l' r' (g j) = candidate M R a l r j := by
  unfold candidate
  rw [h.group]
  rcases Sym2.eq_iff.mp (h.ends j) with hh|hh
  · rw [hh.1,hh.2]
  · rw [hh.1,hh.2,flip]

noncomputable def renumber (g : Fin n → Fin m) (P : Finset (Link V n)) :=
  P.image fun e => (g e.1,e.2)

omit [Fintype V] in
lemma renumber_token (x : V) :
    Sum.inr x ∈ (renumber g P).biUnion vertices ↔ Sum.inr x ∈ P.biUnion vertices := by
  simp only [mem_biUnion,renumber,exists_mem_image,path_mem]

omit [Fintype V] in
lemma renumber_label (j : Fin n) (hj : Sum.inl j ∈ P.biUnion vertices) :
    Sum.inl (g j) ∈ (renumber g P).biUnion vertices := by
  obtain ⟨e,he,hj⟩ := mem_biUnion.mp hj
  exact mem_biUnion.mpr ⟨_,mem_image_of_mem _ he,label_mem.mpr (congrArg g (label_mem.mp hj))⟩

omit [Fintype V] in
lemma renumber_links (g : Fin n → Fin m) (P : Finset (Link V n)) :
    links (renumber g P) = links P := by
  unfold links
  congr 1
  ext e
  simp only [Set.mem_image,mem_coe,renumber,exists_mem_image]

omit [Fintype V] in
lemma renumber_matched (hg : Function.Injective g) (hm : Matched vertices P) :
    Matched vertices (renumber g P) := by
  intro u hu v hv hne
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hu
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hv
  have hh := disjoint_left.mp (hm x hx y hy (by rintro rfl; exact hne rfl))
  refine disjoint_left.mpr ?_
  rintro (j|z) hj hz
  · have he : x.1 = y.1 := hg ((label_mem.mp hj).symm.trans (label_mem.mp hz))
    exact hh (label_mem.mpr rfl) (label_mem.mpr he)
  · rw [path_mem] at hj hz
    exact hh ((path_mem (x := z)).mpr hj) (path_mem.mpr hz)

omit [Fintype Y] in
lemma Reindex.retain (h : Reindex a l r a' l' r' g)
    (hp : P ⊆ triples (retain (candidate M R a l r) f)) :
    renumber g P ⊆ triples (retain (candidate M R a' l' r') f) := by
  rintro e he
  obtain ⟨⟨j,w⟩,hj,rfl⟩ := mem_image.mp he
  apply mem_triples.mpr
  change w ∈ (unmarked (candidate M R a' l' r' (g j)) f).edgeSet
  rw [h.candidates]
  exact mem_triples.mp (hp hj)

omit [Fintype V] in
lemma renumber_left (S : Finset V) :
    leftOver (renumber g P) S = leftOver P S := by
  ext x
  simp only [leftOver,mem_filter,renumber_token]

omit [Fintype V] [Fintype Y] in
lemma renumber_first (R : I → Fin k → Y → Finset V) (i : I) (c : Fin k) :
    first (renumber g P) R i c = first P R i c := by
  ext u v
  simp only [first,renumber_links]

end LinearArboricity.Cycles.StageRanks
