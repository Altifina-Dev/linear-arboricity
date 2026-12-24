import LinearArboricity.WaitingBoardFree

/-! The no-tag child graphs have maximum degree two and large girth.
The input to this step is the passage test and second transfer. -/

open Finset SimpleGraph
open scoped Classical

namespace LinearArboricity.Terminal.Free
open LocalLemma Sampling Sequence Trace Directions

universe u

variable {V : Type u} [Fintype V] {G H : SimpleGraph V} {s : Sym2 V → Bool}
    {v u w z : V} {S : Slots G s} {hs : H ≤ G} {y : V → Bool}
    {l m N t : ℕ}

lemma arrows_small {B : Board H (Sym2 V)} {A : Type*}
    (R : Raw B (Sym2 V) A l m) (he : R.id = B.sign) (f : Sym2 V) :
    (arrows B f).card ≤ 2*m := by
  let Q := R.route f
  let L := (range Q.len).image fun i => (Q.atV i,Q.atV (i+1))
  let T := (range Q.len).image fun i => (Q.atV (i+1),Q.atV i)
  have hc : arrows B f ⊆ L ∪ T := by
    rintro ⟨u,v⟩ h
    simp only [arrows,mem_filter,mem_univ,true_and] at h
    obtain ⟨ha,hb⟩ := h
    have hu := R.holds s(u,v) ha
    rw [he,hb] at hu
    obtain ⟨i,hi,hh⟩ := hu
    rcases Sym2.eq_iff.mp hh with ⟨h1,h2⟩|⟨h1,h2⟩
    · exact mem_union_left _ (mem_image.mpr ⟨_,mem_range.mpr hi,Prod.ext h1 h2⟩)
    · exact mem_union_right _ (mem_image.mpr ⟨_,mem_range.mpr hi,Prod.ext h2 h1⟩)
  refine (card_le_card hc).trans ((card_union_le _ _).trans ?_)
  rw [two_mul]
  exact Nat.add_le_add (card_image_le.trans ((card_range _).le.trans (R.short f)))
    (card_image_le.trans ((card_range _).le.trans (R.short f)))

structure Children (H : SimpleGraph V) (N : ℕ) (G : Bool → SimpleGraph V) : Prop where
  cover : G false ⊔ G true = H
  disjoint : Disjoint (G false) (G true)
  degree : ∀ c v, (G c).degree v ≤ 2
  girth : ∀ c, Girth (G c) N

theorem make_children (S : Slots G s) (hs : H ≤ G) (hg : Girth G (17*l))
    (hl : 2 < l) (ht : 0 < t) (ht' : 3*t < l) (hm : 0 < m)
    (hc : Clear H (S.rule hs) y l m)
    (hb : ∀ P : Sequence H, P.len = m → ¬ P.passage (S.rule hs) y)
    (budget : cost N (2*m) t + N * cost N (2*m) t ≤ 1/4) :
    ∃ G', Children H N G' := by
  let B := S.board hs y
  obtain ⟨R,hr,_,_⟩ := hc.raw (B := B) hm hb (fun _ _ _ h x c => Slots.different (S := S) (hs := hs) (y := y) h x c)
  have hg' : Girth H (17*l) := by
    intro v p hp
    have hh := hg v _ (hp.mapLe hs)
    rwa [← Walk.length_edges,sub_edges,Walk.length_edges] at hh
  have hg'' : Girth H (4*l) := fun v p hp => lt_of_le_of_lt (by omega) (hg' v p hp)
  have hh : Many B l t N := R.free hg' hl ht'
    (fun _ _ _ _ he => by rw [hr]; exact he)
  obtain ⟨x,hx⟩ := Trace.choose hg'' (by omega) ht (arrows_small R hr) hh budget
  obtain ⟨hu,hv⟩ := S.partitions hs x y
  exact ⟨B.graph x,hu,hv,S.bound hs x y,hx⟩

end LinearArboricity.Terminal.Free
