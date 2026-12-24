import LinearArboricity.WaitingTraceIndex

/-! The trace tests rule out every short cycle in either child graph. -/

open Finset SimpleGraph
open scoped Classical

namespace LinearArboricity.Terminal.Trace
open LocalLemma Sampling Sequence Directions Board

universe u

variable {V F : Type u} {G : SimpleGraph V} {B : Board G F} {l t N D : ℕ}

def Board.graph (B : Board G F) (x : F → Bool) (c : Bool) : SimpleGraph V where
  Adj u v := G.Adj u v ∧ x (B.sign s(u,v)) = B.need c s(u,v)
  symm := by
    intro u v h
    exact ⟨h.1.symm,by rw [Sym2.eq_swap]; exact h.2⟩
  loopless := fun _ h => h.1.ne rfl

lemma Board.sub (x : F → Bool) (c : Bool) : B.graph x c ≤ G :=
  fun _ _ h => h.1

lemma long_cycle {x : F → Bool} (hg : Girth G (4*l))
    (hx : ∀ i : Index B l N, ¬ i.bad x) (c : Bool) :
    Girth (B.graph x c) N := by
  intro u p hp
  by_contra! hle
  have hn := hg u _ (hp.mapLe (B.sub x c))
  rw [← Walk.length_edges,sub_edges,Walk.length_edges] at hn
  let P : Sequence G := ⟨p.length,p.getVert,fun _ hi => (p.adj_getVert_succ hi).1,by
    intro i j hi hi' hj he
    by_cases h : j = 0
    · exact hp.getVert_injOn' (by simp; omega) (by simp; omega) he
    · exact hp.getVert_injOn ⟨hi,hi'.le⟩ ⟨by omega,hj⟩ he⟩
  have hc : Cycle l N P := ⟨hn,hle,by simp [P]⟩
  have hr : B.runs x c P P.len := fun _ hi => (p.adj_getVert_succ hi).2
  obtain ⟨i,hi⟩ := Index.complete hc hr
  exact hx i hi

variable [Fintype F] [Fintype V]

theorem tests (hg : Girth G (4*l)) (hl : 0 < l) (ht : 0 < t)
    (hd : ∀ f, (arrows B f).card ≤ D) (hm : Many B l t N) :
    DirectTests fair (fun x => ∀ c, Girth (B.graph x c) N) (cost N D t) N := by
  obtain ⟨C⟩ := serial hd
  refine ⟨Index B l N,inferInstance,Index.reads,fun i => event i.bad,
    fun _ _ => event_nn _ _,?_,Index.size,?_,?_⟩
  · intro i x y h
    simp only [event,i.depends x y h]
  · intro f
    refine Trace.charge (P := Index.path) (c := Index.clr) (f := f)
      (E := Index.bad) C hg hl ht ?_ ?_ ?_ hm ?_ ?_ ?_
    · intro i _
      have hh := i.cycle.1
      exact ⟨by omega,by omega,i.cycle.2.1⟩
    · exact fun _ h => (mem_filter.mp h).2
    · exact fun i _ => i.cycle.2.2
    · exact fun _ _ _ h => h
    · exact fun i _ => i.property
    · exact fun i _ j _ => Index.eq i j
  · intro x hall
    refine long_cycle hg ?_
    intro i hi
    have := hall i
    simp [event,hi] at this

theorem choose (hg : Girth G (4*l)) (hl : 0 < l) (ht : 0 < t)
    (hd : ∀ f, (arrows B f).card ≤ D) (hm : Many B l t N)
    (h : cost N D t + N * cost N D t ≤ 1/4) :
    ∃ x, ∀ c, Girth (B.graph x c) N := by
  obtain ⟨x,_,hx⟩ := (tests hg hl ht hd hm).choose fair_pos fair_sum
    (by unfold cost; positivity) h
  exact ⟨x,hx⟩

end LinearArboricity.Terminal.Trace
