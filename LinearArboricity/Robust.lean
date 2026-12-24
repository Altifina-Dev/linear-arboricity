import LinearArboricity.Ear

/-! A connected bridgeless subgraph stays connected after any one
edge is forbidden. We express connectivity by constancy of predicates.
This makes the induction under ear addition local. -/

open Finset SimpleGraph
open scoped Classical

namespace LinearArboricity.Potential

universe u

variable {V : Type u} {G : SimpleGraph V} {x y z : V}
    {U : Finset V} {F : Finset (Sym2 V)}

def Robust (U : Finset V) (F : Finset (Sym2 V)) : Prop :=
  ∀ (e : Sym2 V) (P : V → Prop), (∀ x y, s(x,y) ∈ F → s(x,y) ≠ e → (P x ↔ P y)) →
    ∀ x ∈ U, ∀ y ∈ U, P x ↔ P y

theorem along {P : V → Prop} (p : G.Walk x y)
    (h : ∀ a b, s(a,b) ∈ p.edges → (P a ↔ P b)) : P x ↔ P y := by
  induction p with
  | nil => rfl
  | cons e p ih =>
    exact (h _ _ (List.mem_cons_self)).trans (ih fun a b ha => h a b (List.mem_cons_of_mem _ ha))

theorem trail_lock {P : V → Prop} {e : Sym2 V} (p : G.Walk x y)
    (hn : p.edges.Nodup) (he : P x ↔ P y)
    (h : ∀ a b, s(a,b) ∈ p.edges → s(a,b) ≠ e → (P a ↔ P b)) :
    ∀ z ∈ p.support, P z ↔ P y := by
  induction p with
  | nil => simp
  | @cons a b c adj p ih =>
    rw [Walk.edges_cons,List.nodup_cons] at hn
    have hh (u v) (hu : s(u,v) ∈ p.edges) := h u v (List.mem_cons_of_mem _ hu)
    have hb : P b ↔ P c := by
      by_cases eq : s(a,b) = e
      · exact along p fun u v hu => hh u v hu (fun ht => hn.1 ((ht.trans eq.symm) ▸ hu))
      · exact (h a b List.mem_cons_self eq).symm.trans he
    intro z hz
    rw [Walk.support_cons,List.mem_cons] at hz
    rcases hz with rfl | hz
    · exact he
    · exact ih hn.2 hb hh z hz

theorem Robust.add (h : Robust U F) (hx : x ∈ U) (hy : y ∈ U) {p : G.Walk x y}
    (hn : p.edges.Nodup) : Robust (U ∪ p.support.toFinset) (F ∪ p.edges.toFinset) := by
  intro e P hb
  have hold := h e P (fun u v he => hb u v (mem_union_left _ he))
  have hnew := trail_lock (e := e) (P := P) p hn (hold x hx y hy)
    (fun u v he => hb u v (mem_union_right _ (List.mem_toFinset.mpr he)))
  have he (z) (hz : z ∈ U ∪ p.support.toFinset) : P z ↔ P y :=
    (mem_union.mp hz).elim (fun hu => hold z hu y hy) (fun hp => hnew z (List.mem_toFinset.mp hp))
  exact fun v hv w hw => (he v hv).trans (he w hw).symm

theorem Internal.add (h : Internal U F) (p : G.Walk x y) :
    Internal (U ∪ p.support.toFinset) (F ∪ p.edges.toFinset) := by
  intro u v he
  rcases mem_union.mp he with he | he
  · exact ⟨mem_union_left _ (h u v he).1,mem_union_left _ (h u v he).2⟩
  · have hh := List.mem_toFinset.mp he
    exact ⟨mem_union_right _ (List.mem_toFinset.mpr (p.fst_mem_support_of_mem_edges hh)),
      mem_union_right _ (List.mem_toFinset.mpr (p.snd_mem_support_of_mem_edges hh))⟩

end LinearArboricity.Potential
