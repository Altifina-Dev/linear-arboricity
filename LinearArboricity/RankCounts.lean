import LinearArboricity.RadiusCap
import LinearArboricity.Ranks

/-! The orientation tests obey both incidence bounds, uniformly
in the number of vertices. -/

open Finset Real SimpleGraph
open scoped Classical

namespace LinearArboricity.Splitting
open Diffusion Potential Scale

universe u

variable {V C : Type u} [Fintype V] [Fintype C] {G H : SimpleGraph V}
    {D K : ℕ} {a : V → V → ℕ} {E : Finset (Sym2 V)}
    {x y v : V} {e : Sym2 V}

noncomputable local instance (priority := 2500) rankDec : DecidableEq (Sym2 V) :=
  fun _ _ => Classical.propDecidable _

theorem Ranks.counts (r : Ranks G H D a) (d : Transfer.Large K D) :
    Counts D (outs G H D a) (orientCap D) := by
  constructor
  · intro p
    have hu : outs G H D a p ⊆ (G.neighborFinset p.2).image (fun y => s(p.2,y)) := by
      intro e he
      obtain ⟨_,y,_,ha,_,eq⟩ := mem_out.mp he
      exact mem_image.mpr ⟨y,(mem_neighborFinset _ _ _).mpr (r.sub ha),eq⟩
    exact (card_le_card hu).trans (card_image_le.trans (r.degree _))
  intro e
  obtain ⟨x,y,rfl⟩ : ∃ x y, e = s(x,y) := Sym2.inductionOn e fun x y => ⟨x,y,rfl⟩
  apply le_trans _ (radius_cap d)
  apply Nat.cast_le.mpr
  apply le_trans _ (Body.ball_le r.degree (Body.radius D) x)
  apply card_le_card_of_injOn Prod.fst
  · intro p hp
    obtain ⟨hv,z,hz,_,_,he⟩ := mem_out.mp (mem_filter.mp hp).2
    have hx : x ∈ Body.ball G p.1 (Body.radius D) := by
      rcases Sym2.eq_iff.mp he with h | h
      · exact h.1 ▸ hv
      · exact h.2 ▸ hz
    obtain ⟨_,w,hw⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨mem_univ _,w.reverse,by simpa using hw⟩
  · intro p hp q hq he
    obtain ⟨_,v,_,_,hv,hv'⟩ := mem_out.mp (mem_filter.mp hp).2
    obtain ⟨_,w,_,_,hw,hw'⟩ := mem_out.mp (mem_filter.mp hq).2
    apply Prod.ext he
    rcases Sym2.eq_iff.mp (hv'.trans hw'.symm) with h | h
    · exact h.1
    rw [he,h.1,h.2] at hv
    exact (hv.not_ge hw.le).elim

noncomputable def rows (G H : SimpleGraph V) (D : ℕ) (a : V → V → ℕ)
    (E : Finset (Sym2 V)) (p : V × V) := outs G H D a p ∩ E

theorem Ranks.rows (r : Ranks G H D a) (d : Transfer.Large K D) :
    Counts D (Splitting.rows G H D a E) (orientCap D) :=
  (r.counts d).restrict (fun _ => inter_subset_left)

end LinearArboricity.Splitting
