import LinearArboricity.WaitingTrialNumber

/-! The marking by vertex, pair index and sign distinguishes
incident darts. It gives the real positions of a pairing. -/

open Finset SimpleGraph
open scoped Classical

namespace LinearArboricity.Terminal.Project.Input.Numbering
open Signs Splitting Links Free.Slots

variable {V U I : Type*} [Fintype V] [Fintype I] [Fintype U]
    {G : SimpleGraph V} {T K : Finset V} {p : V → V → Bool}
    {Q : Finset (Option U)} {D : Input V I U} {x : Edge G I Q → Bool}
    {e f : Signs.Dart (Edge G I Q)} {a b : V × Bool} {v u w : V}

variable (N : D.Numbering K p x)

def mark (a : V × Bool) (e : Signs.Dart (Edge G I Q)) : Position V (Extra Q) :=
  (.inl (a.1,N.number a (x e.1) e),x e.1)

lemma distinct (ha : site K a = a) (hb : site K b = b)
    (he : tail (D.ends G K p Q) e = .inl a) (hf : tail (D.ends G K p Q) f = .inl b)
    (hh : N.mark a e = N.mark b f) : e = f := by
  obtain ⟨hu,hx⟩ := Prod.mk.inj hh
  obtain ⟨hv,hn⟩ := Prod.mk.inj (Sum.inl.inj hu)
  have heq : a = b := by
    by_cases h : a.1 ∈ K
    · rw [N.fixed _ _ _ h,N.fixed _ _ _ (hv ▸ h)] at hn
      exact Prod.ext hv hn
    · refine ha.symm.trans (Eq.trans ?_ hb)
      simp [site,← hv,h]
  subst b
  rw [hx] at hn
  exact N.unique a _ (mem_filter.mpr ⟨Free.all_ends he,hx⟩)
    (mem_filter.mpr ⟨Free.all_ends hf,rfl⟩) hn

noncomputable def real (h : G.Adj v u) : RealEdge G :=
  ⟨s(v,u),mem_edgeFinset.mpr h⟩

noncomputable def left (h : G.Adj v u) :=
  (ends_at (e := real h) (x := v) (y := u) rfl).choose

noncomputable def dart (I : Type*) (Q : Finset (Option U)) (h : G.Adj v u) :
    Signs.Dart (Edge G I Q) := (.inl (real h),left h)

omit [Fintype I] [Fintype U] in
lemma dart_tail (h : G.Adj v u) :
    tail (D.ends G K p Q) (dart I Q h) = .inl (slot K p v u) := by
  obtain ⟨hh,ht⟩ := (ends_at (e := real h) (x := v) (y := u) rfl).choose_spec
  change Sum.inl (slot K p (endsOf G (real h) (left h))
    (endsOf G (real h) (!(left h)))) = _
  unfold left
  rw [hh,ht]

noncomputable def start (x : Edge G I Q → Bool) (e : Sym2 V) : Bool :=
  if h : e ∈ G.edgeFinset then x (.inl ⟨e,h⟩) else false

noncomputable def index (v u : V) :=
  if h : G.Adj v u then N.number (slot K p v u) (x (dart I Q h).1) (dart I Q h) else false

lemma real_mark (h : G.Adj v u) :
    N.mark (slot K p v u) (dart I Q h) =
      (.inl (v,N.index v u),start x s(v,u)) := by
  rw [index,dif_pos h,start,dif_pos (mem_edgeFinset.mpr h)]
  rfl

noncomputable def pairing : Free.Slots G (start x) where
  number := N.index
  unique v u w hu hw hs hh := by
    have he := N.distinct (site_slot K p v u) (site_slot K p v w) (dart_tail hu)
      (dart_tail hw) (by rw [real_mark,real_mark,hs,hh])
    have ht : real hu = real hw := Sum.inl.inj (congrArg Prod.fst he)
    exact (Sym2.eq_iff.mp (show s(v,u) = s(v,w) from congrArg Subtype.val ht)).elim
      And.right (fun h => h.2.trans h.1)

lemma at_pair (h : G.Adj v u) :
    N.pairing.realPos (fun _ => false) (Extra Q) v u = N.mark (slot K p v u) (dart I Q h) := by
  rw [real_mark]
  simp [realPos,seat,part,pairing]

lemma retained (hv : v ∈ K) (h : G.Adj v u) : N.pairing.number v u = p v u := by
  change N.index v u = _
  rw [index,dif_pos h,N.fixed _ _ _ hv]
  simp [slot,hv]

end LinearArboricity.Terminal.Project.Input.Numbering
