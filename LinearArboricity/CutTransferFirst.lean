import LinearArboricity.CutTransferEven

/-!
The first joins, as actual edges of the free graph. At a fixed
edge both tokens and the color are determined by its unique label.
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

noncomputable def first (P : Finset (Link V n)) (R : I → Fin k → Y → Finset V)
    (i : I) (c : Fin k) : SimpleGraph Y where
  Adj u v := u ≠ v ∧ ∃ x ∈ R i c u, ∃ y ∈ R i c v, (links P).Adj x y
  symm _ _ h := by
    obtain ⟨hne,x,hx,y,hy,he⟩ := h
    exact ⟨hne.symm,y,hy,x,hx,he.symm⟩
  loopless _ h := h.1 rfl

namespace StageMatching

variable (h : StageMatching T M R d q t a l r f P) (b : Post T M R d q t)
include h b

lemma seen (hx : x ∈ R i c u) (hy : y ∈ R i c v) (he : (links P).Adj x y) :
    ∃ j, (j,s(x,y)) ∈ P ∧ a j = i ∧ s(l j,r j) = s(u,v) := by
  obtain ⟨j,hj⟩ := (links_mem h.subset s(x,y)).mp he
  have hh : (retain (candidate M R a l r) f j).Adj x y := mem_triples.mp (h.subset hj)
  rcases hh.1.2.2 with ⟨e,h₁,h₂⟩ | ⟨e,h₂,h₁⟩ <;>
    have h₃ := b.unique _ _ _ _ _ _ _ h₁ hx <;>
    have h₄ := b.unique _ _ _ _ _ _ _ h₂ hy <;>
    refine ⟨j,hj,h₃.1,Sym2.eq_iff.mpr ?_⟩
  · exact Or.inl ⟨h₃.2.2,h₄.2.2⟩
  · exact Or.inr ⟨h₄.2.2,h₃.2.2⟩

lemma first_eligible (i : I) (c : Fin k) : first P R i c ≤ eligible T M R d i := by
  rintro u v ⟨_,x,hx,y,hy,he⟩
  obtain ⟨j,_,rfl,hj⟩ := h.seen b hx hy he
  change s(u,v) ∈ (eligible T M R d (a j)).edgeSet
  rw [← hj]
  exact h.adj j

lemma first_le (i : I) (c : Fin k) : first P R i c ≤ (T i).R :=
  (h.first_eligible b _ _).trans (free_le _ _ _ _ _)

lemma first_unique {z w : V} {e : Fin k} (hn : u ≠ v)
    (hx : x ∈ R i c u) (hy : y ∈ R i c v) (he : (links P).Adj x y)
    (hz : z ∈ R i e u) (hw : w ∈ R i e v) (hh : (links P).Adj z w) :
    x = z ∧ y = w ∧ c = e := by
  obtain ⟨j,hj,h₁,h₂⟩ := h.seen b hx hy he
  obtain ⟨m,hm,h₃,h₄⟩ := h.seen b hz hw hh
  obtain rfl : j = m := h.unique _ _ (h₁.trans h₃.symm) (h₂.trans h₄.symm)
  have heq : (j,s(x,y)) = (j,s(z,w)) := by
    by_contra ht
    exact disjoint_left.mp (h.matching _ hj _ hm ht) (label_mem.mpr rfl) (label_mem.mpr rfl)
  rcases Sym2.eq_iff.mp (congrArg Prod.snd heq) with h | h
  · exact ⟨h.1,h.2,(b.unique _ _ _ _ _ _ _ hx (h.1.symm ▸ hz)).2.1⟩
  · exact (hn (b.unique _ _ _ _ _ _ _ hx (h.1.symm ▸ hw)).2.2).elim

lemma first_apart (i : I) : Waiting.Apart (first P R i) univ := by
  rintro c _ e _ u v ⟨hn,x,hx,y,hy,he⟩ ⟨_,z,hz,w,hw,hh⟩
  exact (h.first_unique b hn hx hy he hz hw hh).2.2

lemma first_degree (i : I) (c : Fin k) (u : Y) :
    (first P R i c).degree u + (leftOver P (R i c u)).card = (R i c u).card := by
  let S := taken P (R i c u)
  have hh (x : V) (hx : x ∈ S) : ∃ v, u ≠ v ∧ ∃ y ∈ R i c v, (links P).Adj x y := by
    obtain ⟨hl,hr⟩ := mem_filter.mp hx
    obtain ⟨y,hy⟩ := h.link_used.mp hr
    obtain ⟨v,hv,he⟩ := h.link_site b hl hy
    exact ⟨v,he.ne,y,hv,hy⟩
  choose g hn hgy using hh
  have he : S.card = (first P R i c).degree u := by
    rw [← card_neighborFinset_eq_degree]
    refine card_bij g (fun x hx ↦ (mem_neighborFinset _ _ _).mpr
      ⟨hn x hx,x,(mem_filter.mp hx).1,hgy x hx⟩) ?_ ?_
    · intro x hx z hz h'
      obtain ⟨y,hy,he⟩ := hgy x hx
      obtain ⟨w,hw,hh⟩ := hgy z hz
      rw [← h'] at hw
      exact (h.first_unique b (hn x hx) (mem_filter.mp hx).1 hy he
        (mem_filter.mp hz).1 hw hh).1
    · intro v hv
      obtain ⟨_,x,hx,y,hy,he⟩ := (mem_neighborFinset _ _ _).mp hv
      have hh : x ∈ S := mem_filter.mpr ⟨hx,h.link_used.mpr ⟨y,he⟩⟩
      obtain ⟨w,hw,he'⟩ := hgy x hh
      have hd := links_degree h.subset h.matching x
      rw [← card_neighborFinset_eq_degree] at hd
      have h' := card_le_one_iff.mp hd ((mem_neighborFinset _ _ _).mpr he')
        ((mem_neighborFinset _ _ _).mpr he)
      exact ⟨x,hh,(b.unique _ _ _ _ _ _ _ hw (h'.symm ▸ hy)).2.2⟩
  rw [← he]
  exact filter_card_add_filter_neg_card_eq_card (fun x ↦ Sum.inr x ∈ P.biUnion vertices)

end StageMatching
end LinearArboricity.Cycles.StageRanks
