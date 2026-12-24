import LinearArboricity.WaitingScoreSamples

/-! The mixed sign test from the sample and tag incidence data. -/

open Real Finset SimpleGraph
open scoped Classical

namespace LinearArboricity.Terminal.Project
open Payment Fragments Links Scale Body Scores Outlet

universe u

variable {V J W A U : Type u} [Fintype W] [Fintype J] [Fintype V] [Fintype A]
    {I : Type*} [Fintype I] {tags : J → W → V → Finset I}
    {D : Input (W × V) I U} {T : Finset (W × V)}
    {p : W × V → W × V → Bool} {F : SimpleGraph (W × V)}
    {k d K : ℕ} {j : J} {task : J → Task V k}
    {B : A → ↥T → Finset I} {sample : A → Finset ↥T}
    {U₀ : A → Finset J}

noncomputable def volume (task : J → Task V k) (j : J) : ℝ := (verts (task j).J).card

def scoreTests (D : Input (W × V) I U) (tags : J → W → V → Finset I)
    (sample : A → Finset ↥T) (B : A → ↥T → Finset I) (d : ℕ)
    (task : J → Task V k) (f : I → Bool) :=
  Passed tags (isLarge task d) (volume task) f (fun Z => Outlet.read sample Z B)
    (fun _ => pointsAt D) d

lemma Samples.checked (h : Samples D tags sample B U₀ d) (hd : Transfer.Large K d)
    (hw : Fintype.card W ≤ d) (hf : D.FitsIn F T p)
    (hu : Distinct tags) (ht : Room tags task 2) (f : I → Bool) :
    Admissible tags (isLarge task d) d K k (scoreTests D tags sample B d task f) (J × W) := by
  have he (Z a) (e : I) (he : e ∈ Outlet.read sample Z B a) :
      ∃ j ∈ U₀ a, e ∈ Fragments.tagsAt tags j := by
    obtain ⟨x,hx,he⟩ := mem_biUnion.mp he
    exact h.support _ _ (mem_filter.mp hx).1 _ he
  have hg (Z a) (e : I) (_he : e ∈ Outlet.read sample Z B a) : |pointsAt D e| ≤ 1 := by
    cases hz : (D.place e).2 <;> norm_num [pointsAt,hz]
  have hw' (j) (hj : isLarge task d j) : (d:ℝ)^3 ≤ volume task j := by
    have hh : ¬ (verts (task j).J).card ≤ d^3 := hj
    unfold volume
    exact_mod_cast (not_le.mp hh).le
  have ht' (j) (_hj : isLarge task d j) (i : W) :
      ((bundle tags j i).card:ℝ) ≤ 4*volume task j := by
    unfold volume
    exact_mod_cast bundle_bound ht j i
  exact (mixed hd hw (h.read_size hd hf) he h.family h.rows hg hw' ht' f).admissible hu k (J × W)

end LinearArboricity.Terminal.Project
