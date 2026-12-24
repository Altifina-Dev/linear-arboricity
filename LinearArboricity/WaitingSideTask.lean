import LinearArboricity.WaitingSideLarge

/-! Translate signed tag sums into the payment cost of each child.
The ordering of the colours is arbitrary. -/

open Real Finset SimpleGraph
open scoped Classical

namespace LinearArboricity.Terminal.Project
open Payment Signs Splitting Links Scale

universe u

variable {V J W : Type u} [Fintype W] [Fintype J] [Fintype V]
    {I : Type*} {tags : J → W → V → Finset I}
    {f z : I → Bool} {k d : ℕ} {j : J} {a : ℝ} {task : Task V k}
    {order : W × Bool ≃ Fin k}

structure Matches (task : Task V k) (tags : J → W → V → Finset I) (j : J)
    (order : W × Bool ≃ Fin k) (f z : I → Bool) : Prop where
  count : ∀ i c v, task.tag (order (i,c)) v = ((tags j i v).filter fun a => z a = c).card
  left : ∀ i v e, e ∈ tags j i v → (f e = true ↔ v ∈ task.A)
  right : ∀ i v e, e ∈ tags j i v → (f e = false ↔ v ∈ task.B)

omit [Fintype W] [Fintype J] [Fintype V] in
lemma Matches.signed (h : Matches task tags j order f z) (v : V) (i : W) (c : Bool) :
    (∑ e ∈ tags j i v, if z e = c then value (f e) else 0) =
      (if v ∈ task.A then (task.tag (order (i,c)) v:ℤ) else 0) -
      (if v ∈ task.B then (task.tag (order (i,c)) v:ℤ) else 0) := by
  let S := (tags j i v).filter fun e => z e = c
  rw [← sum_filter,h.count]
  have hh (e) (he : e ∈ S) :
      value (f e) = (if v ∈ task.A then 1 else 0) - (if v ∈ task.B then 1 else 0) := by
    simp only [← h.left _ _ _ (mem_filter.mp he).1,← h.right _ _ _ (mem_filter.mp he).1]
    cases f e <;> simp [value]
  rw [sum_congr rfl hh,sum_const,nsmul_eq_mul]
  split <;> split <;> simp [S]

omit [Fintype W] [Fintype J] in
lemma Matches.cost (h : Matches task tags j order f z) (hu : Fragments.Distinct tags)
    (i : W) (c : Bool) :
    (task.cost (order (i,c)):ℝ) = (|branch (bundle tags j i) f z c|:ℝ) := by
  have hd : (↑(univ : Finset V) : Set V).PairwiseDisjoint (tags j i) := by
    intro v _ u _ hne
    exact disjoint_left.mpr fun e he he' => hne (hu _ _ _ _ _ _ _ he he').2.2
  have hh : branch (bundle tags j i) f z c =
      (task.left (order (i,c)):ℤ) - (task.right (order (i,c)):ℤ) := by
    rw [branch,diff,sum_filter,bundle,sum_biUnion hd]
    simp_rw [h.signed _ i c]
    rw [sum_sub_distrib,← sum_filter,← sum_filter]
    simp [Task.left,Task.right]
  rw [hh]
  have ht : (task.cost (order (i,c)):ℤ) =
      |(task.left (order (i,c)):ℤ) - task.right (order (i,c))| := by
    unfold Task.cost Task.plus Task.minus
    rw [abs_eq_max_neg]
    omega
  exact_mod_cast ht

omit [Fintype J] in
lemma Matches.total (h : Matches task tags j order f z) (hu : Fragments.Distinct tags) :
    (∑ c, (task.cost c:ℝ)) =
      ∑ i, ∑ c, (|branch (bundle tags j i) f z c|:ℝ) := by
  rw [← Equiv.sum_comp order,Fintype.sum_prod_type]
  exact sum_congr rfl fun i _ => sum_congr rfl fun c _ => h.cost hu i c

end LinearArboricity.Terminal.Project
