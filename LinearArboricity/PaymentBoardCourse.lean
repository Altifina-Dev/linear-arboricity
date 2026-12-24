import LinearArboricity.Course
import LinearArboricity.CountStart

/-! Initial physical tasks for a stage. The two panels are the
actual sides of the expander, and the initial multiplicities
are the degrees of the coarse virtual edges. -/

open Finset SimpleGraph Real
open scoped Classical

namespace LinearArboricity.Channel
open Payment Fragments Scale Splitting Transfer Potential Body

universe u

variable {V : Type u} [Fintype V] {b : Setup V} {i : b.Time} {s : Position b i.val}
    {A : Finset (Finset V)} {D : b.Tasks i} {k r n y : ℕ}
    {I U : Type u} [Fintype I] [Fintype U]

lemma first_tasks (s : Position b i.val) : ∃ D : b.Tasks i, Matches (i := i) b.P b.Q s.D D := by
  choose L hl using (fun j : b.BodyID => (b.expander j).sides)
  let D : b.Tasks i := fun j =>
    ⟨j.val,Waiting.free (s.D j) (fun a => b.Q a j.val) i,b.Q i j.val,
      verts j.val ∩ L j,verts j.val \ L j,fun _ _ => 0⟩
  refine ⟨D,fun _ => rfl,?_,?_,?_,fun _ => rfl,fun _ => rfl⟩
  · intro j u v h
    have hu := mem_verts.mpr ⟨_,h⟩
    have hv := mem_verts.mpr ⟨_,h.symm⟩
    simp only [D,mem_inter,hu,hv,true_and]
    exact hl j u v h
  · intro j
    ext u
    simp only [D,mem_union,mem_inter,mem_sdiff]
    tauto
  · intro j
    exact disjoint_left.mpr fun _ h h' => (mem_sdiff.mp h').2 (mem_inter.mp h).2

lemma course_panels (m : Matches (i := i) b.P b.Q s.D D) (j : b.BodyID) :
    Panels (D j) := by
  constructor
  · intro a
    rw [m.body,← m.union]
    cases a
    · exact subset_union_right
    · exact subset_union_left
  · intro a v hv u hu
    have ha := (mem_neighborFinset _ _ _).mp hu
    rw [m.reserve] at ha
    have he := b.pools.sub _ _ j.property ha
    have hh := m.left j v u he
    cases a
    · have h' : u ∈ verts j.val := mem_verts.mpr ⟨_,he.symm⟩
      rw [← m.union] at h'
      exact (mem_union.mp h').resolve_left (hh.mp hv)
    · exact (m.left j _ _ he.symm).mpr (disjoint_right.mp (m.disjoint j) hv)

lemma course_source (m : Matches (i := i) b.P b.Q s.D D) :
    Source D (fun j => b.tags j i) b.d := by
  refine ⟨fun j => (m.union j).trans (by rw [m.body]),m.disjoint,
    course_panels m,?_,?_,?_⟩
  · intro j
    rw [m.body]
    exact (b.ready.tagged _ j.property).stages i
  · intro j v
    rw [m.body]
    exact degree_le_of_le (portion_sub _ _)
  · intro v
    have hs (j : b.BodyID) : b.tags j i v ≤ j.val.degree v :=
      degree_le_of_le (portion_sub _ _)
    refine (sum_le_sum (fun j _ => hs j)).trans ?_
    letI := Body.adjDec (b.G \ (b.L₀ ⊔ b.M₀))
    have hf := b.prepared.bundle.family
    have he := hf.degree v
    rw [← Finset.sum_attach] at he
    exact (he.ge.trans ((degree_le_of_le hf.le).trans (b.prepared.bounded v).le))

theorem first_course (s : Position b i.val) (ha : Watch b.d 5 A)
    (hn : (n:ℝ) ≤ L2 b.d^25) (hw : LargeWalk b.d) :
    ∃ D : b.Tasks i, Course b i s A D n := by
  obtain ⟨D,hm⟩ := first_tasks (i := i) s
  exact ⟨D,ha,hm,course_source hm,hn,hw,less_transfer b.transfer⟩

end LinearArboricity.Channel
