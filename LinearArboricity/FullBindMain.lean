import LinearArboricity.FullBuildParams
import LinearArboricity.FullBindFinish
import LinearArboricity.FullLineStart

/-! Every ordinary stage places its full family of sockets. -/

open Finset SimpleGraph Real
open scoped Classical

namespace LinearArboricity.Sockets
open Payment Fragments Scale Splitting Channel

universe u

theorem main : CompleteMain.{u} := by
  intro V _ _ b params σ u₀ δ Y _ hδ hready hclear i s A ha
  have hh : Disjoint (b.E i) (Y i) := by
    refine disjoint_left.mpr ?_
    intro e he hf
    exact hclear i e hf (edgeSet_mono (show First.full b ≤ b.G from sdiff_le)
      (mem_list.mp ((First.branch b i).1 he)))
  obtain ⟨D,c⟩ := first_course (i := i) s ha
    (Nat.floor_le (pow_nonneg b.large.regular.pos.le 25)) params.walk
  obtain ⟨I,U,_,_,p,w,R,hp,h,a⟩ := Line.enter c (hready i) hh
  obtain ⟨r,y,J,_,q,F,T,hs,hq,hm,he,hy⟩ := hp.reach c (hδ i) a h
  obtain ⟨l,hl⟩ := RoundBoard.levels b i
  exact Line.finish c params params.one params.transfer hs (hclear i) hq hm rfl he hy hl

end LinearArboricity.Sockets
