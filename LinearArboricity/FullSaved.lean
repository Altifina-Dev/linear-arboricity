import LinearArboricity.FullWatchWindows
import LinearArboricity.FullExactOutput

/-! A sharper overlap count leaves room for every window in the
archive. All later stages inherit these sets by Archive.advance. -/

open Finset SimpleGraph Real
open scoped Classical

namespace LinearArboricity.Payment
open Body Scale Waiting Splitting

universe u

variable {V : Type u} [Fintype V]
variable {b : Setup V} {i : b.Time} {s : Position b i.val}
    {A W : Finset (Finset V)} {v u : V}
    {c : ColorsAt b i s A}
    {z : Moves c c.saved} {R : Moves.Places c}
open Cycles Cycles.StageRanks Cut Cut.Draw Cut.Join


open Terminal.Sequence

namespace Route

variable (r : Route z R)

lemma watch_every (hs : Picked r) (g : Scale.Growth 60000000 b.d) :
    Watch b.d 3 r.fullWatch := by
  refine ⟨(r.all_sets hs g).size,fun v => ?_⟩
  rw [fullWatch,filter_union]
  refine (card_union_le _ _).trans ((Nat.add_le_add (show _ ≤ b.d*2+b.d*b.d from ?_) (c.all_windows.overlap v)).trans ?_)
  · let U := univ.filter fun j => v ∈ verts (c.T j).J
    let B (j : b.BodyID) := univ.image fun k => pathEnds (r.pool j k)
    have he : r.watched.filter (fun X => v ∈ X) ⊆
        c.saved.filter (fun X => v ∈ X) ∪ U.biUnion B := by
      intro X hx
      obtain ⟨hx,hv⟩ := mem_filter.mp hx
      rcases mem_union.mp hx with hx | hx
      · exact mem_union_left _ (mem_filter.mpr ⟨hx,hv⟩)
      obtain ⟨j,hj,hx⟩ := mem_biUnion.mp hx
      refine mem_union_right _ (mem_biUnion.mpr ⟨j,mem_filter.mpr ⟨hj,?_⟩,hx⟩)
      obtain ⟨k,_,rfl⟩ := mem_image.mp hx
      exact r.piece_support j k hv
    have hu : U.card ≤ b.d := by
      have hh := z.paid.inputs.overlap v
      exact Nat.cast_le.mp (hh.trans ((pow_le_pow_right₀ b.large.regular.one
        (by decide : 12 ≤ 5000)).trans (b.large.separate.trans (four_le b.large))))
    have hb (j) (_ : j ∈ U) : (B j).card ≤ b.d :=
      card_image_le.trans (by simpa [Setup.Ink] using b.stages i)
    exact (card_le_card he).trans ((card_union_le _ _).trans
      (Nat.add_le_add (c.local_load v) ((card_biUnion_le_card_mul U B b.d hb).trans
        (Nat.mul_le_mul_right _ hu))))
  · have ht := b.sampling.degree
    rw [sq,pow_succ',sq,← Nat.mul_add,← Nat.mul_add]
    exact Nat.mul_le_mul_left _ (by nlinarith only [ht])

end Route
end LinearArboricity.Payment
