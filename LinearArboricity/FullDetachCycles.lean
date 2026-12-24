import LinearArboricity.FullDetachGraph

/-! No change in the cycle index when leaf edges are adjoined.
The proof gives both directions at the level of cycles as walks. -/

open Finset SimpleGraph Real
open scoped Classical

namespace LinearArboricity.Cycles.Detach

universe u

variable {V U W : Type u} {G H : SimpleGraph V} {f : U → V} {Q : U → Prop}

lemma lift_walk {a b : V ⊕ U} (p : (augment G f Q).Walk a b)
    (hp : ∀ e : U, Sum.inr e ∉ p.support)
    {x y : V} (ha : a = .inl x) (hb : b = .inl y) :
    ∃ q : G.Walk x y, q.map (includeOld G f Q) = p.copy ha hb := by
  induction p generalizing x y with
  | nil =>
    cases ha
    cases hb
    exact ⟨.nil,rfl⟩
  | @cons a b c e q ih =>
    subst a c
    cases b with
    | inr i => exact (hp i (by simp)).elim
    | inl z =>
      have hq : ∀ i : U, Sum.inr i ∉ q.support := by
        intro i hi
        exact hp i (by simp [hi])
      obtain ⟨r,hr⟩ := ih hq (x := z) (y := y) rfl rfl
      refine ⟨.cons (old_adj.mp e) r,?_⟩
      rw [Walk.map_cons,hr]
      rfl

lemma only_old {a : V ⊕ U} {p : (augment G f Q).Walk a a} (hp : p.IsCycle)
    (e : U) : Sum.inr e ∉ p.support := by
  intro he
  let c := p.rotate he
  have hc : c.IsCycle := hp.rotate he
  have hh (w) (h : (augment G f Q).Adj (.inr e) w) : w = .inl (f e) := by
    cases w
    · exact congrArg Sum.inl h.1.symm
    · exact (fresh_adj h).elim
  exact hc.snd_ne_penultimate ((hh _ (c.adj_snd hc.not_nil)).trans
    (hh _ (c.adj_penultimate hc.not_nil).symm).symm)

lemma project_cycle {a : V ⊕ U} {p : (augment G f Q).Walk a a} (hp : p.IsCycle) :
    ∃ (x : V) (q : G.Walk x x), q.IsCycle ∧ p.edgeSet = (old U).sym2Map '' q.edgeSet := by
  cases a with
  | inr e => exact (only_old hp e p.start_mem_support).elim
  | inl x =>
    obtain ⟨q,hq⟩ := lift_walk p (only_old hp) rfl rfl
    have hh : q.map (includeOld G f Q) = p := hq
    refine ⟨x,q,(Walk.map_isCycle_iff_of_injective
      (f := includeOld G f Q) Sum.inl_injective).mp (hh.symm ▸ hp),?_⟩
    rw [← hh,Walk.edgeSet_map]
    rfl

lemma augment_acyclic (h : G.IsAcyclic) : (augment G f Q).IsAcyclic := by
  intro a p hp
  obtain ⟨x,q,hq,_⟩ := project_cycle hp
  exact h q hq

variable {q n : ℕ} {F : Fin q → SimpleGraph V} {r : Fin q} {C : Fin n → SimpleGraph V}

theorem augment_index (a : Index F r C) (f : U → V) (Q : Fin q → U → Prop) :
    Index (fun i ↦ augment (F i) f (Q i)) r (fun j ↦ (C j).map (old U)) := by
  refine ⟨fun _ _ h ↦ a.injective (map_injective _ h),?_,?_⟩
  · intro j
    obtain ⟨i,hi,x,p,hp,he⟩ := a.inColor j
    exact ⟨i,hi,.inl x,p.map (includeOld (F i) f (Q i)),hp.map
      (show Function.Injective (includeOld (F i) f (Q i)) from Sum.inl_injective),by
        rw [edgeSet_map,Walk.edgeSet_map,he]; rfl⟩
  · intro i hi x p hp
    obtain ⟨y,z,hz,he⟩ := project_cycle hp
    obtain ⟨j,hj⟩ := a.covers i hi y z hz
    exact ⟨j,by rw [edgeSet_map,hj,he]⟩

end LinearArboricity.Cycles.Detach
