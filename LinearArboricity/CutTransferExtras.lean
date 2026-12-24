import LinearArboricity.CutTransferStageMatching

/-!
The missed controls count exactly the additional ports in each of the
three families of token sets.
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

noncomputable def leftOver (P : Finset (Link V n)) (S : Finset V) :=
  S.filter fun x ↦ Sum.inr x ∉ P.biUnion vertices

noncomputable def more (P : Finset (Link V n)) (f : V → Bool) (S : Finset V) :=
  (leftOver P S).filter fun x ↦ f x = false

omit [Fintype V] in
lemma more_unique {S : Finset V} (hx : x ∈ more P f S) : x ∈ S :=
  (mem_filter.mp (mem_filter.mp hx).1).1

lemma StageMatching.none_marked (h : StageMatching T M R d q t a l r f P)
    (hx : Sum.inr x ∈ P.biUnion vertices) : f x = false := by
  obtain ⟨⟨j,e⟩,he,hx⟩ := mem_biUnion.mp hx
  induction e using Sym2.inductionOn with
  | _ y z =>
    have hh : (retain (candidate M R a l r) f j).Adj y z := mem_triples.mp (h.subset he)
    rcases Sym2.mem_iff.mp (path_mem.mp hx) with rfl | rfl
    · exact hh.2.1
    · exact hh.2.2

lemma StageMatching.more_count (h : StageMatching T M R d q t a l r f P) (S : Finset V) :
    ((leftOver P S).card : ℝ) - (S.filter fun x ↦ f x).card = (more P f S).card := by
  have he : (leftOver P S).filter (fun x ↦ f x = true) = S.filter (fun x ↦ f x = true) := by
    ext x
    simp only [leftOver,mem_filter]
    exact ⟨fun h ↦ ⟨h.1.1,h.2⟩,fun ⟨h₁,h₂⟩ ↦
      ⟨⟨h₁,fun he ↦ (by decide : true ≠ false) (h₂.symm.trans (h.none_marked he))⟩,h₂⟩⟩
  have hh := filter_card_add_filter_neg_card_eq_card (s := leftOver P S) (fun x ↦ f x = true)
  rw [he] at hh
  simp only [Bool.not_eq_true] at hh
  rw [sub_eq_iff_eq_add',← Nat.cast_add]
  exact_mod_cast hh.symm

omit [Fintype V] in
lemma free_end (f : V → Bool) (x : V) :
    free f (Sum.inr x : Point V n) ↔ f x = false :=
  ⟨fun h ↦ h _ rfl,fun h _ hu ↦ (Sum.inr.inj hu).symm ▸ h⟩

omit [Fintype V] in
lemma more_control {B : Type*} (P : Finset (Link V n)) (f : V → Bool)
    (S : Finset B) (U : B → Finset V) (hu : ∀ i j x, x ∈ U i → x ∈ U j → i = j) :
    (((S.biUnion U).image (Sum.inr : V → Point V n)).filter (free f) \
      P.biUnion vertices).card = ∑ j ∈ S, (more P f (U j)).card := by
  have hd : (S : Set B).PairwiseDisjoint (fun j ↦ more P f (U j)) := by
    intro i _ j _ hn
    exact disjoint_left.mpr fun x hx hy ↦ hn (hu i j x (more_unique hx) (more_unique hy))
  rw [← card_biUnion hd,← card_image_of_injective (S.biUnion fun j ↦ more P f (U j)) (Sum.inr_injective (α := Fin n))]
  congr 1
  ext y
  cases y with
  | inl j => simp
  | inr x =>
    simp only [mem_sdiff,mem_filter,free_end,mem_image,Sum.inr.injEq,exists_eq_right,
      mem_biUnion,more,leftOver]
    grind

lemma StageMatching.neighbor (h : StageMatching T M R d q t a l r f P)
    (b : Post T M R d q t) (i : I) (c : Fin k) (v : ↥(verts (T i).J)) :
    ∑ u ∈ (T i).Q.neighborFinset v, (((leftOver P (R i c u)).card : ℝ) - mark (R i c) f u) ≤
      4*q/height d := by
  have hh := h.missed ⟨i,.inr (.inr (.inl (c,v)))⟩
  simp only [activeControls,controls,sizes] at hh
  rw [more_control _ _ _ _ (fun _ _ _ hx hy ↦ (b.unique _ _ _ _ _ _ _ hx hy).2.2),
    Nat.cast_sum] at hh
  simp only [Cut.Draw.mark,h.more_count]
  exact hh.trans_eq (by ring)

lemma StageMatching.side (h : StageMatching T M R d q t a l r f P)
    (b : Post T M R d q t) (i : I) (c : Fin k) (w : Bool) :
    ∑ u ∈ (if w then (T i).A else (T i).B), (((leftOver P (R i c u)).card : ℝ) - mark (R i c) f u) ≤
      2*(verts (T i).J).card/height d := by
  have hh := h.missed ⟨i,.inr (.inr (.inr (c,w)))⟩
  simp only [activeControls,controls,sizes] at hh
  rw [more_control _ _ _ _ (fun _ _ _ hx hy ↦ (b.unique _ _ _ _ _ _ _ hx hy).2.2),
    Nat.cast_sum] at hh
  simp only [Cut.Draw.mark,h.more_count]
  exact hh

lemma StageMatching.vertex (h : StageMatching T M R d q t a l r f P)
    (b : Post T M R d q t) (i : I) (v : ↥(verts (T i).J)) :
    ∑ c, (((leftOver P (R i c v)).card : ℝ) - mark (R i c) f v) ≤ 4*q/height d := by
  have hh := h.missed ⟨i,.inr (.inl v)⟩
  simp only [activeControls,controls,sizes] at hh
  rw [more_control _ _ _ _ (fun _ _ _ hx hy ↦ (b.unique _ _ _ _ _ _ _ hx hy).2.1),
    Nat.cast_sum] at hh
  simp only [Cut.Draw.mark,h.more_count]
  exact hh.trans_eq (by ring)

end LinearArboricity.Cycles.StageRanks
