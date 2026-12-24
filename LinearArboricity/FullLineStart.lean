import LinearArboricity.FullLineReach
import LinearArboricity.PaymentEndOpening

/-! Reorient the group at stage entry, then place the sockets in
the remaining positions of the two new copies. -/

open Finset SimpleGraph Real
open scoped Classical

namespace LinearArboricity.Sockets.Line
open Channel
open Payment Fragments Scale Splitting Transfer Potential

universe u

variable {V : Type u} [Fintype V] {b : Setup V} {i : b.Time} {s : Position b i.val}
    {A : Finset (Finset V)} {D : b.Tasks i} {k r n y : ℕ}
    {I U : Type u} [Fintype I] [Fintype U]

variable {σ : Spec V} {u₀ : Dir V} {S : Bag V} {R : I → Bag V} {δ : ℝ}

open First Payment.Prime.Marked

variable {o : V → V → Bool}

lemma fresh_seats (hs : Seats σ S u₀ (b.E i) b.o (b.ks.get i))
    (ho : DirectedSet (b.E i) o) (hq : Quota (b.E i) o (b.ks.get i)) :
    ∃ w, Seats σ S w (b.E i) o (b.ks.get i) := by
  obtain ⟨_,_,_,h⟩ := branch b i
  have he : (wholeGraph b i).edgeFinset = b.E i := whole_edges b i
  have hd := h.directed
  rw [← he] at hs ho hq hd ⊢
  exact occupy ho hq (hs.degree hd)

lemma fit (D : b.Tasks i) (h : Seats σ S u₀ (b.E i) o (b.ks.get i)) :
    RoomFor σ u₀ (fun _ : UnitGroup => S) (labels D o) (fun _ => edgeList (b.real i)) (fun _ => o) (b.ks.get i) := by
  letI : DecidableEq UnitGroup.{u} := Classical.typeDecidableEq _
  intro g v y
  let R := occupied (edgeList (b.real i)) o v y
  let S := occupied (b.E i) o v y
  have hs : R ⊆ S := occupied_sub (real_in b i)
  have hh : (stripe (labels D o) g v y).card ≤ (S \ R).card := by
    refine card_le_card_of_injOn (fun z => z.2.1.val) ?_ ?_
    · intro z hz
      obtain ⟨_,_,hv,hy⟩ := mem_filter.mp hz
      change z.2.2 = y at hy
      subst y
      exact mem_sdiff.mpr ⟨mem_occupied.mpr ⟨(tagged_edge z).1,hv⟩,
        fun h => invisible z (mem_occupied.mp h).1⟩
    · intro z hz w hw he
      exact tag_eq (tag_id he) he ((mem_filter.mp hz).2.2.2.trans (mem_filter.mp hw).2.2.2.symm)
  have hx := (Nat.add_le_add_left hh R.card).trans
    (by rw [add_comm,card_sdiff_add_card_eq_card hs] : R.card + (S \ R).card ≤ S.card)
  have hy := h v y
  exact (show ∀ a b c d k : ℕ, a+b ≤ d → d+c ≤ k → a+c+b ≤ k from by
    intros; omega) _ _ _ _ _ hx hy

theorem enter (c : Course b i s A D n)
    (ready : Sockets.Ready σ u₀ b.o δ (b.ks.get i) (b.E i) S)
    (hd : Disjoint (b.E i) S) :
    ∃ (I U : Type u) (_ : Fintype I) (_ : Fintype U)
      (p : Board b i s A D n (b.ks.get i) 0 0 I U), ∃ w R,
        Broad σ w S R p δ ∧ High p ∧ Sharp p := by
  obtain ⟨o,ho,hq,he⟩ := First.fresh b i
  obtain ⟨w,hw⟩ := fresh_seats ready.1 ho hq
  let p : Board b i s A D n (b.ks.get i) 0 0 First.UnitGroup (First.Tag b i) :=
    ⟨s.L,s.M,s.X,fun _ => edgeList (b.real i),fun _ => o,First.labels D o,
      First.exposure s A,First.data c ho hq,fun _ => ho.sub (First.real_in b i),
      fun _ => First.real_sub b i,First.left D o,First.right o c.matches_task⟩
  refine ⟨_,_,_,_,p,w,fun _ => S,⟨⟨?_,Line.fit D hw,?_⟩,fun _ => ready.2⟩,
    fun _ => First.stable s he ho hq,First.data_sharp c ho⟩
  · exact ⟨fun _ => Subset.refl _,fun _ he =>
      ⟨default,he,fun _ _ => Subsingleton.elim _ _⟩⟩
  · exact fun _ => hd.mono_left (First.real_in b i)

end LinearArboricity.Sockets.Line
