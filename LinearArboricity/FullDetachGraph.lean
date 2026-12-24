import LinearArboricity.FullDetachInput

/-! Adjoin a distinct vertex for every detached edge. A color class uses
a subset of these leaf edges and leaves all other new vertices isolated. -/

open Finset SimpleGraph Real
open scoped Classical

namespace LinearArboricity.Cycles.Detach

universe u

variable {V U W : Type u} {G H : SimpleGraph V} {f : U → V} {Q : U → Prop}

def old (U : Type u) : V ↪ V ⊕ U := ⟨Sum.inl,Sum.inl_injective⟩

def fresh (V : Type u) : U ↪ V ⊕ U := ⟨Sum.inr,Sum.inr_injective⟩

def incident (G : SimpleGraph V) (f : U → V) (Q : U → Prop) :
    V ⊕ U → V ⊕ U → Prop
  | .inl v, .inl w => G.Adj v w
  | .inl v, .inr e => f e = v ∧ Q e
  | .inr e, .inl v => f e = v ∧ Q e
  | .inr _, .inr _ => False

def augment (G : SimpleGraph V) (f : U → V) (Q : U → Prop) : SimpleGraph (V ⊕ U) where
  Adj := incident G f Q
  symm := by rintro (v|e) (w|e') h <;> first | exact h | exact SimpleGraph.Adj.symm h
  loopless := by rintro (v|e) h; exact G.loopless v h; exact h

def includeOld (G : SimpleGraph V) (f : U → V) (Q : U → Prop) : G →g augment G f Q :=
  ⟨Sum.inl,fun h ↦ h⟩

@[simp] lemma old_adj {v w : V} : (augment G f Q).Adj (.inl v) (.inl w) ↔ G.Adj v w := Iff.rfl
@[simp] lemma left_adj {v : V} {e : U} :
    (augment G f Q).Adj (.inl v) (.inr e) ↔ f e = v ∧ Q e := Iff.rfl
@[simp] lemma right_adj {v : V} {e : U} :
    (augment G f Q).Adj (.inr e) (.inl v) ↔ f e = v ∧ Q e := Iff.rfl
@[simp] lemma fresh_adj {e e' : U} : ¬(augment G f Q).Adj (.inr e) (.inr e') := id

lemma no_fresh {e : U} {v} : ¬(G.map (old U)).Adj (.inr e) v := by
  rintro ⟨x,_,_,he,_⟩
  cases he

lemma no_new (h : ∀ e, ¬Q e) : augment G f Q = G.map (old U) := by
  ext a b
  cases a <;> cases b
  · rename_i v w
    exact (map_adj_apply (G := G) (f := old U) (a := v) (b := w)).symm
  · exact iff_of_false (fun he ↦ h _ he.2) (fun he ↦ no_fresh he.symm)
  · exact iff_of_false (fun he ↦ h _ he.2) no_fresh
  · exact iff_of_false fresh_adj no_fresh

lemma keep_le (h : G ≤ H) : G.map (old U) ≤ augment H f Q := by
  rintro _ _ ⟨x,y,hxy,rfl,rfl⟩
  exact h hxy

lemma old_support (G : SimpleGraph V) (u : V) :
    Sum.inl u ∈ (G.map (old U)).support ↔ u ∈ G.support := by
  rw [support_map]
  exact (old U).injective.mem_set_image

lemma fresh_support (G : SimpleGraph V) (e : U) : Sum.inr e ∉ (G.map (old U)).support :=
  fun ⟨_,h⟩ ↦ no_fresh h

variable [Fintype V] [Fintype U]

noncomputable local instance (priority := 2500) adjDec (L : SimpleGraph W) :
    DecidableRel L.Adj := fun _ _ ↦ Classical.propDecidable _

lemma old_degree (G : SimpleGraph V) (f : U → V) (Q : U → Prop) (v : V) :
    (augment G f Q).degree (.inl v) =
      G.degree v + (univ.filter fun e ↦ f e = v ∧ Q e).card := by
  let A := (G.neighborFinset v).map (old U)
  let B := (univ.filter fun e ↦ f e = v ∧ Q e).map (fresh V)
  have he : (augment G f Q).neighborFinset (.inl v) = A ∪ B := by
    ext x
    cases x <;> simp [A,B,old,fresh]
  have hd : Disjoint A B := by
    refine disjoint_left.mpr ?_
    rintro (x|e) hx hy
    · simp [B,fresh] at hy
    · simp [A,old] at hx
  rw [← card_neighborFinset_eq_degree,he,card_union_of_disjoint hd]
  unfold A B
  rw [card_map,card_map,card_neighborFinset_eq_degree]

lemma fresh_degree (G : SimpleGraph V) (f : U → V) (Q : U → Prop) (e : U) :
    (augment G f Q).degree (.inr e) = if Q e then 1 else 0 := by
  rw [← card_neighborFinset_eq_degree]
  by_cases h : Q e
  · have hh : (augment G f Q).neighborFinset (.inr e) = {.inl (f e)} := by
      ext w
      cases w <;> simp [h,eq_comm]
    simp [hh,h]
  · have hh : (augment G f Q).neighborFinset (.inr e) = ∅ := by
      ext w
      cases w <;> simp [h]
    simp [hh,h]

lemma mapped_old (G : SimpleGraph V) (v : V) :
    (G.map (old U)).degree (.inl v) = G.degree v := by
  rw [← no_new (f := fun _ : U ↦ v) (Q := fun _ ↦ False) (fun _ ↦ id),old_degree]
  simp

lemma mapped_fresh (G : SimpleGraph V) (e : U) :
    (G.map (old U)).degree (.inr e) = 0 := by
  rw [← card_neighborFinset_eq_degree]
  have he : (G.map (old U)).neighborFinset (.inr e) = ∅ :=
    eq_empty_iff_forall_notMem.mpr fun _ h ↦ no_fresh ((mem_neighborFinset _ _ _).mp h)
  simp [he]

end LinearArboricity.Cycles.Detach
