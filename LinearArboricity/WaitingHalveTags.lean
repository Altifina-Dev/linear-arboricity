import LinearArboricity.WaitingReserveOutcome

/-! Align the tag names, activation and samples in a split.
A copy of each sample is carried into both children. -/

open Real Finset SimpleGraph
open scoped Classical

namespace LinearArboricity.Terminal.Project
open Payment Fragments Links Scale Body Scores Directions

universe u

variable {V J W R I : Type u} [Fintype R] [Fintype W] [Fintype J] [Fintype V]
    [Fintype I] {G : SimpleGraph V} {k d K c : ℕ} {task : J → Task V k}
    {limit q t low η : ℝ} {L : W → SimpleGraph V} {tags : J → W → V → Finset I}
    {loc : I → W × V} {i : W} {B : Finset J} {v : V} {z : I → Bool} {part : I → Bool}
    {T : Finset (W × V)} {p : W × V → W × V → Bool}
    {sample : W → Qualified G task d limit → Finset V}
    {name : I → R} {bit : I → Bool}

noncomputable def branchTags (tags : J → W → V → Finset I) (z : I → Bool)
    (j : J) (i : W × Bool) (v : V) :=
  (tags j i.1 v).filter fun e => z e = i.2

def branchLoc (loc : I → W × V) (z : I → Bool) (e : I) := (((loc e).1,z e),(loc e).2)

def assigned (loc : I → W × V) (part : I → Bool) (e : I) := (loc e,part e)

def forget (x : (W × Bool) × V) := (x.1.1,x.2)

noncomputable def duplicate (T : Finset (W × V)) :=
  univ.filter fun x => forget x ∈ T

def copyParts (p : W × V → W × V → Bool) (x y : (W × Bool) × V) := p (forget x) (forget y)

def copySample (sample : W → Qualified G task d limit → Finset V) (i : W × Bool) := sample i.1

def nextGraph (C : W → Bool → SimpleGraph V) (i : W × Bool) := C i.1 i.2

omit [Fintype W] [Fintype J] [Fintype I] [Fintype V] in
lemma branch_distinct (h : Distinct tags) (z : I → Bool) : Distinct (branchTags tags z) := by
  rintro j ⟨i,b⟩ v l ⟨s,t⟩ w e he he'
  obtain ⟨he,hb⟩ := mem_filter.mp he
  obtain ⟨he',ht⟩ := mem_filter.mp he'
  obtain ⟨rfl,rfl,rfl⟩ := h _ _ _ _ _ _ _ he he'
  exact ⟨rfl,Prod.ext rfl (hb.symm.trans ht),rfl⟩

omit [Fintype W] [Fintype J] [Fintype I] [Fintype V] in
lemma branch_place (h : ∀ j i v e, e ∈ tags j i v → loc e = (i,v)) (z : I → Bool) :
    ∀ j i v e, e ∈ branchTags tags z j i v → branchLoc loc z e = (i,v) := by
  rintro j ⟨i,b⟩ v e he
  obtain ⟨he,hb⟩ := mem_filter.mp he
  simp only [branchLoc,h _ _ _ _ he,hb]

omit [Fintype W] [Fintype J] [Fintype I] in
lemma branch_present (b : Bool) :
    present (branchTags tags z) (i,b) B ⊆ present tags i B := by
  intro v hv
  obtain ⟨j,hj,e,he⟩ := (mem_filter.mp hv).2
  exact mem_filter.mpr ⟨mem_univ _,j,hj,e,(mem_filter.mp he).1⟩

omit [Fintype W] [Fintype J] [Fintype I] [Fintype V] in
lemma branch_marks (b : Bool) :
    marked (branchTags tags z) B (i,b) v = (marked tags B i v).filter fun e => z e = b := by
  ext e
  simp [marked,branchTags]
  aesop

noncomputable def reads (tags : J → W → V → Finset I)
    (sample : W → Qualified G task d limit → Finset V) (a : Query W G task d limit) :=
  (sample a.1 a.2).biUnion fun v => marked tags (selected a) a.1 v

noncomputable def vector (part : I → Bool) (e : I) : ℝ := if part e then 1 else -1

omit [Fintype W] [Fintype I] in
lemma reads_sum (hu : Distinct tags) (sample : W → Qualified G task d limit → Finset V)
    (part : I → Bool) (a : Query W G task d limit) :
    ∑ e ∈ reads tags sample a, vector part e =
      ∑ v ∈ sample a.1 a.2, localScore tags part (selected a) a.1 v := by
  unfold reads
  refine sum_biUnion ?_
  intro v _ w _ hn
  refine disjoint_left.mpr fun e he he' => ?_
  obtain ⟨j,_,hj⟩ := mem_biUnion.mp he
  obtain ⟨l,_,hl⟩ := mem_biUnion.mp he'
  exact hn (hu _ _ _ _ _ _ _ hj hl).2.2

end LinearArboricity.Terminal.Project
