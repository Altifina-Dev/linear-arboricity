import LinearArboricity.WaitingDartSum

/-! A partition of hubs preserved by the loose positions also
separates the hubs in the padded graph of raw edges. -/

open Finset
open scoped Classical

namespace LinearArboricity.Terminal.Links
open Signs

variable {V E I J : Type*} [Fintype I] [Fintype E] {key : I → E}
    {node : I → Option V} {U : Finset V}

def StableAt (node : I → Option V) (key : I → E) (Z : V → Prop) :=
  ∀ i j v w, node i = some v → node j = some w → key i = key j → (Z v ↔ Z w)

def SeparatedBy (node : I → Option V) (key : I → E) (U : Finset V) :=
  ∀ v ∈ U, ∀ w ∈ U, (∀ Z, StableAt node key Z → (Z v ↔ Z w)) → v = w

namespace Layout

variable (p : Layout key) {Z : V → Prop}

def side (node : I → Option V) (key : I → E) (Z : V → Prop) (e : E) :=
  ∃ i v, node i = some v ∧ key i = e ∧ Z v

def extend (node : I → Option V) (key : I → E) (Z : V → Prop) : Place V E → Prop :=
  Sum.elim Z (fun a => side node key Z a.1)

omit [Fintype I] [Fintype E] in
lemma stable (h : StableAt node key Z) (e : E) (b : Bool) :
    extend node key Z (p.ends node e b) ↔ side node key Z e := by
  generalize he : p.ends node e b = a
  cases a with
  | inl v =>
    obtain ⟨i,hi,hv⟩ := (p.hub_end (node := node) (e,b) v).mp he
    have hh := p.first i
    rw [hi] at hh
    refine ⟨fun hz => ⟨i,v,hv,hh.symm,hz⟩,?_⟩
    rintro ⟨j,w,hw,hj,hz⟩
    exact (h i j v w hv hw (hh.symm.trans hj.symm)).mpr hz
  | inr d =>
    have hh := p.leaf node (e,b) d he
    subst d
    rfl

omit [Fintype I] [Fintype E] in
lemma separates (hs : SeparatedBy node key U) (S : Finset E) :
    Separated (p.ends node) S (U.image Sum.inl) := by
  intro u hu v hv h
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hu
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hv
  refine congrArg Sum.inl (hs x hx y hy ?_)
  intro Z hZ
  exact h (extend node key Z) (fun e _ =>
    (p.stable hZ e false).trans (p.stable hZ e true).symm)

omit [Fintype E] in
lemma family_count (node : I → Option V) (U : Finset V) (S : Finset E) :
    ∑ v ∈ U.image Sum.inl, degree (p.ends node) S v =
      (univ.filter fun i => (∃ v ∈ U, node i = some v) ∧ key i ∈ S).card := by
  rw [sum_image Sum.inl_injective.injOn]
  simp_rw [p.number]
  let T := fun v => (atHub node v).filter fun i => key i ∈ S
  have hd : (↑U : Set V).PairwiseDisjoint T := by
    intro v _ w _ h
    exact disjoint_left.mpr fun i hi hi' => h (Option.some.inj
      (((mem_filter.mp (mem_filter.mp hi).1).2).symm.trans (mem_filter.mp (mem_filter.mp hi').1).2))
  rw [← card_biUnion hd]
  refine congrArg Finset.card ?_
  ext i
  simp only [mem_biUnion,T,atHub,mem_filter,mem_univ,true_and]
  aesop

end Layout
end LinearArboricity.Terminal.Links
