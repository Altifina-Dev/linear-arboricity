import LinearArboricity.WaitingReserveRows
import LinearArboricity.WaitingScoreAll

/-! A reservation consists of the sample in each group and the
two halves of positions at each activated vertex. Its score is
computed from the actual tags in the current group. -/

open Real Finset SimpleGraph
open scoped Classical

namespace LinearArboricity.Terminal.Project
open Payment Fragments Links Scale Body Scores Directions

universe u

variable {V J W : Type u} [Fintype W] [Fintype J] [Fintype V]
    {I : Type*} {G : SimpleGraph V} {k d K : ℕ} {task : J → Task V k} {limit q t low : ℝ}
    {L : W → SimpleGraph V} {tags : J → W → V → Finset I} {T : Finset (W × V)}
    {p : W × V → W × V → Bool} {part : I → Bool}
    {sample : W → Qualified G task d limit → Finset V}

noncomputable def marked (tags : J → W → V → Finset I) (B : Finset J) (i : W) (v : V) :=
  B.biUnion fun j => tags j i v

noncomputable def localScore (tags : J → W → V → Finset I) (part : I → Bool)
    (B : Finset J) (i : W) (v : V) : ℝ :=
  ∑ e ∈ marked tags B i v, if part e then 1 else -1

structure Saved (L : W → SimpleGraph V) (tags : J → W → V → Finset I)
    (T : Finset (W × V)) (p : W × V → W × V → Bool) (part : I → Bool)
    (sample : W → Qualified G task d limit → Finset V) (low : ℝ) : Prop where
  active : ∀ i B, ∀ v ∈ sample i B, (i,v) ∈ T
  support : ∀ i B, sample i B ⊆ grounds task B.val
  score : ∀ i B, low ≤ ∑ v ∈ sample i B, localScore tags part B.val i v
  returning : ∀ i B, ∀ v ∈ sample i B, ∀ u, Returning (L i) (present tags i B.val)
    (window d) v u → p (i,v) (i,u) = true

noncomputable def locations (T : Finset (W × V))
    (sample : W → Qualified G task d limit → Finset V) (a : Query W G task d limit) :=
  univ.filter fun x : ↥T => x.val.1 = a.1 ∧ x.val.2 ∈ sample a.1 a.2

noncomputable def blocksAt (tags : J → W → V → Finset I)
    (a : Query W G task d limit) (x : ↥T) := marked tags (selected a) a.1 x.val.2

omit [Fintype W] in
lemma location_inj (T : Finset (W × V)) (sample : W → Qualified G task d limit → Finset V)
    (a : Query W G task d limit) :
    Set.InjOn (fun x : ↥T => x.val.2) ↑(locations T sample a) := by
  intro x hx y hy he
  exact Subtype.ext (Prod.ext ((mem_filter.mp hx).2.1.trans (mem_filter.mp hy).2.1.symm) he)

omit [Fintype W] in
lemma Saved.image (h : Saved L tags T p part sample low) (a : Query W G task d limit) :
    (locations T sample a).image (fun x => x.val.2) = sample a.1 a.2 := by
  ext v
  constructor
  · intro hv
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hv
    exact (mem_filter.mp hx).2.2
  · intro hv
    exact mem_image.mpr ⟨⟨(a.1,v),h.active _ _ _ hv⟩,
      mem_filter.mpr ⟨mem_univ _,rfl,hv⟩,rfl⟩

omit [Fintype W] in
lemma Saved.reserved (h : Saved L tags T p part sample low) :
    Reserved L tags (locations T sample) (blocksAt tags) p (qualify G task d limit) d := by
  intro i B hB
  refine ⟨(i,⟨B,hB⟩),fun _ hx => (mem_filter.mp hx).2.1,fun _ _ => rfl,?_⟩
  intro x hx
  exact h.returning i ⟨B,hB⟩ _ (mem_filter.mp hx).2.2

end LinearArboricity.Terminal.Project
