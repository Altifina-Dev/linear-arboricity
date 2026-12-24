import LinearArboricity.PaymentReport

/-! Clean lists for cycles of real edges and joined cycles with
small families. The protected sets were chosen before payments. -/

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

variable (r : Route z R) {Y : Finset V} {k : b.Ink i}
    {w : (r.after k).Walk v v} (hw : w.IsCycle)
    (hp : ∃ x : Port r.P R k, (r.after k).Reachable v (siteOf r.P R k x))
    (h : Picked r) (hy : Loss z.X Y r.watched (iota b.w))

include hy

lemma retain {E : Edges V} (he : E ⊆ (c.F k).edgeFinset)
    (hh : pathEnds E ∈ c.saved) (hc : E.card ≤ 30*(survives E c.X).card) :
    (E.card:ℝ)/100 ≤ (survives E Y).card := by
  have ht := (saved_loss z).follow (hy.relax (show c.saved ⊆ r.watched from subset_union_left)
    le_rfl)
  have hv := b.scales.iota_pos
  exact Clean.retain (c.split.degree k) he (ht _ hh)
    (by positivity) (by linarith only [b.scales.iota_bound]) hc

lemma ring_offer {p : (c.F k).Walk v v} (ht : p.IsCycle) (he : p.edgeSet = w.edgeSet) :
    Offer b Y r.bank r.tickets w.edges.toFinset p.edges.toFinset .stage := by
  have hh : p.edges.toFinset = w.edges.toFinset := by
    ext e
    simp only [List.mem_toFinset]
    exact Set.ext_iff.mp he e
  have hs := Clean.scale b.large
  have hf := Clean.cycle_size b.large (c.split.girth k) ht
  refine ⟨hh.le,by decide,by simp,by simp,fun _ => hf.2,fun _ => ?_⟩
  have hm : Clean.Ring (c.F k) (pathEnds p.edges.toFinset) := ⟨v,p,ht,rfl⟩
  exact r.retain hy (Clean.walk_sub p) (hm.mem b.d)
    (Clean.cycle (c.split.windows k) hs.2.1 ht hf.1)

lemma patch_saved {e : Sym2 (Ends.Tip c.F)}
    (he : eligibleWindow (Ends.mates c.F) R (Ends.Long c.F b.d) k e) :
    ((Ends.piece c.F b.d e).card:ℝ)/100 ≤ (survives (Ends.piece c.F b.d e) Y).card := by
  obtain ⟨x,hx,_⟩ := Ends.chosen he.2.1
  have hk := r.assigned.color he hx
  obtain ⟨_,_,p,_,hp,ht,hs⟩ := (Ends.chosen he.2.1).walk he.1 hx hk
  have hh : Clean.Patch c.F b.d k (pathEnds (Ends.piece c.F b.d e)) :=
    ⟨e,he.1,he.2.1,⟨x,hx,hk⟩,rfl⟩
  rw [hs] at hh ⊢
  exact r.retain hy (Clean.walk_sub p) hh.mem (Clean.path (c.split.windows k) p hp ht)

include hw hp h

lemma small_offer (ha : small b (r.labels k v)) :
    ∃ E, Offer b Y r.bank r.tickets w.edges.toFinset E .small := by
  obtain ⟨B,_,hb,he,hg,hu⟩ := r.selected_windows hw hp r.assigned.fixed r.assigned.path
    (h.exits k _ (r.labels_present hw hp) ha)
  let H := Ends.piece c.F b.d
  have hh (e) (ha : e ∈ B) : H e ⊆ w.edges.toFinset :=
    fun a h => List.mem_toFinset.mpr (he e ha a h)
  refine ⟨B.biUnion H, fun e hx => ?_,by decide,by simp,fun _ => ⟨hb,?_⟩,by simp,fun _ => ?_⟩
  · obtain ⟨x,hx,he⟩ := mem_biUnion.mp hx
    exact hh x hx he
  · intro y hy
    obtain ⟨a,ha,hy⟩ := mem_biUnion.mp hy
    obtain ⟨e,he,ha⟩ := mem_biUnion.mp ha
    exact ⟨H e,mem_image.mpr ⟨e,hu e he y (mem_biUnion.mpr ⟨_,ha,hy⟩),rfl⟩,
      ⟨_,ha⟩,hh e he⟩
  · have hd : (B : Set (Sym2 (Ends.Tip c.F))).PairwiseDisjoint H := by
      intro a ha e he hn
      refine disjoint_left.mpr fun x hx hy => ?_
      obtain ⟨y,hy'⟩ : ∃ v, v ∈ x := by
        induction x using Sym2.inductionOn with
        | _ u v => exact ⟨u,by simp⟩
      exact hn (r.assigned.fixed.unique k a e (hg a ha) (hg e he) y
        (mem_biUnion.mpr ⟨_,hx,Sym2.mem_toFinset.mpr hy'⟩)
        (mem_biUnion.mpr ⟨_,hy,Sym2.mem_toFinset.mpr hy'⟩))
    rw [Clean.card_union B H hd,card_biUnion hd,Nat.cast_sum,Nat.cast_sum,sum_div]
    exact sum_le_sum (fun e he => r.patch_saved hy (hg e he))

end Route
end LinearArboricity.Payment
