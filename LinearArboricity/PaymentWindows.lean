import LinearArboricity.PaymentExits

/-! Fix one length-ℓ subpath of every long component before looking
at the marks, or even at the payments. Paths in a color are disjoint. -/

open Finset SimpleGraph Real
open scoped Classical

namespace LinearArboricity.Payment
open Body Scale Waiting Splitting

universe u

variable {V : Type u} [Fintype V]
variable {b : Setup V} {i : b.Time} {s : Position b i.val}
    {A W : Finset (Finset V)} {v u : V}
    {c : ColorsAt b i s A}
    {z : Moves c W} {R : Moves.Places c}
open Cycles Cycles.StageRanks Cut Cut.Draw Cut.Join

namespace Ends

variable {k d : ℕ} {F : Fin k → SimpleGraph V} {j : Fin k} {x y : Tip F}
    {e a : Sym2 (Tip F)} {S : Finset (Sym2 V)}

noncomputable def piece (F : Fin k → SimpleGraph V) (d : ℕ) (e : Sym2 (Tip F)) :=
  if h : Long F d e then Classical.choose h else ∅

lemma chosen (h : Long F d e) : Window F d e (piece F d e) := by
  rw [piece,dif_pos h]
  exact Classical.choose_spec h

lemma Window.length (h : Window F d e S) : S.card = window d := by
  obtain ⟨_,_,_,_,_,_,p,_,hp,ht,rfl⟩ := h
  rw [List.toFinset_card_of_nodup hp.edges_nodup,Walk.length_edges,ht]

lemma common (he : e ∈ (mates F).edgeFinset) (hx : x ∈ e) (hy : y ∈ e) :
    x.1 = y.1 ∧ (F x.1).Reachable x.2.1 y.2.1 := by
  by_cases hh : x = y
  · subst y
    exact ⟨rfl,Reachable.rfl⟩
  have ha : e = s(x,y) := Sym2.eq_of_ne_mem hh hx hy (by simp) (by simp)
  subst e
  exact (show (mates F).Adj x y from mem_edgeFinset.mp he).2

lemma Window.walk (h : Window F d e S) (he : e ∈ (mates F).edgeFinset)
    (hx : x ∈ e) (hj : x.1 = j) :
    ∃ (u v : V) (p : (F j).Walk u v), (F j).Reachable x.2.1 u ∧
      p.IsPath ∧ p.length = window d ∧ S = p.edges.toFinset := by
  obtain ⟨y,hy,l,hl,u,v,p,hr,hp,ht,hs⟩ := h
  obtain ⟨heq,hxy⟩ := common he hx hy
  obtain rfl : j = l := hj.symm.trans (heq.trans hl)
  have ha : (F j).Reachable x.2.1 y.2.1 :=
    (congrArg (fun m => (F m).Reachable x.2.1 y.2.1) hj).mp hxy
  exact ⟨u,v,p,ha.trans hr,hp,ht,hs⟩

lemma at_end (h : ∀ j v, (F j).degree v ≤ 2) (he : e ∈ (mates F).edgeFinset)
    (ha : a ∈ (mates F).edgeFinset) (hx : x ∈ e) (hy : x ∈ a) : e = a := by
  have hh : ((mates F).incidenceFinset x).card ≤ 1 := by
    rw [card_incidenceFinset_eq_degree,degree h]
  rw [incidenceFinset_eq_filter] at hh
  exact card_le_one.mp hh _ (mem_filter.mpr ⟨he,hx⟩) _ (mem_filter.mpr ⟨ha,hy⟩)

lemma same (h : ∀ j v, (F j).degree v ≤ 2) (he : e ∈ (mates F).edgeFinset)
    (ha : a ∈ (mates F).edgeFinset) (hx : x ∈ e) (hy : y ∈ a) (hj : x.1 = j)
    (hl : y.1 = j) (hr : (F j).Reachable x.2.1 y.2.1) : e = a := by
  by_cases hh : x = y
  · subst y
    exact at_end h he ha hx hy
  have ht : s(x,y) ∈ (mates F).edgeFinset := mem_edgeFinset.mpr (show (mates F).Adj x y from
    ⟨hh,hj.trans hl.symm,(congrArg (fun m => (F m).Reachable x.2.1 y.2.1) hj).mpr hr⟩)
  exact (at_end h he ht hx (by simp)).trans (at_end h ht ha (by simp) hy)

omit [Fintype V] in
lemma reach_path {u v w : V} {H : SimpleGraph V} (p : H.Walk u v)
    (hw : w ∈ pathEnds p.edges.toFinset) : H.Reachable u w := by
  obtain ⟨e,he,hw⟩ := mem_biUnion.mp hw
  have hh := List.mem_toFinset.mp he
  induction e using Sym2.inductionOn with
  | _ x y =>
    rcases Sym2.mem_iff.mp (Sym2.mem_toFinset.mp hw) with rfl | rfl
    · exact ⟨p.takeUntil _ (p.fst_mem_support_of_mem_edges hh)⟩
    · exact ⟨p.takeUntil _ (p.snd_mem_support_of_mem_edges hh)⟩

end Ends

namespace Moves.Assigned

variable (hr : z.Assigned R) {k : b.Ink i} {e : Sym2 (Ends.Tip c.F)}
    {x : Ends.Tip c.F}

include hr

lemma color (h : eligibleWindow (Ends.mates c.F) R (Ends.Long c.F b.d) k e)
    (hx : x ∈ e) : x.1 = k := by
  obtain ⟨j,_,v,hv⟩ := h.2.2 x hx
  exact (hr.place j k v x hv).1

lemma path (k : b.Ink i) (e : Sym2 (Ends.Tip c.F))
    (h : eligibleWindow (Ends.mates c.F) R (Ends.Long c.F b.d) k e)
    (x : Ends.Tip c.F) (hx : x ∈ e) (u v : V)
    (he : s(u,v) ∈ Ends.piece c.F b.d e) : (c.F k).Reachable x.2.1 u ∧ (c.F k).Adj u v := by
  obtain ⟨a,b,p,ha,_,_,hp⟩ := (Ends.chosen h.2.1).walk h.1 hx (hr.color h hx)
  rw [hp,List.mem_toFinset] at he
  exact ⟨ha.trans ⟨p.takeUntil _ (p.fst_mem_support_of_mem_edges he)⟩,p.edges_subset_edgeSet he⟩

lemma fixed : FixedWindows (Ends.mates c.F) R (Ends.Long c.F b.d) (Ends.piece c.F b.d) b.d := by
  refine ⟨fun _ _ h => (Ends.chosen h.2.1).length,?_⟩
  intro k e a he ha v hv hu
  obtain ⟨x,hx,_⟩ := Ends.chosen he.2.1
  obtain ⟨y,hy,_⟩ := Ends.chosen ha.2.1
  have hk := hr.color he hx
  have hl := hr.color ha hy
  obtain ⟨_,_,p,hp,_,_,hp'⟩ := (Ends.chosen he.2.1).walk he.1 hx hk
  obtain ⟨_,_,q,hq,_,_,hq'⟩ := (Ends.chosen ha.2.1).walk ha.1 hy hl
  rw [hp'] at hv
  rw [hq'] at hu
  exact Ends.same c.split.degree he.1 ha.1 hx hy hk hl
    ((hp.trans (Ends.reach_path p hv)).trans (hq.trans (Ends.reach_path q hu)).symm)

end Moves.Assigned
end LinearArboricity.Payment
