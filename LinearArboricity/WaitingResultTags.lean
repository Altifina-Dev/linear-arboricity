import LinearArboricity.WaitingSideCharge

/-! Payment tasks on the chosen colour set. The parents are
cost-two groups. The colour order is an arbitrary equivalence. -/

open Real Finset SimpleGraph
open scoped Classical

namespace LinearArboricity.Terminal.Project
open Payment Signs Splitting Links Scale

universe u

variable {V J W : Type u} [Fintype W] [Fintype J] [Fintype V]
    {I : Type*} [Fintype I] {tags : J → W → V → Finset I}
    {f z : I → Bool} {k d K g l : ℕ} {j : J} {task : J → Task V k}
    {order : W × Bool ≃ Fin k} {large : J → Prop} {place : I → (W × V) × Bool}
    {w : J → ℝ} {β ε s C m D : ℝ}

noncomputable def retag (task : J → Task V k) (tags : J → W → V → Finset I)
    (order : W × Bool ≃ Fin k) (z : I → Bool) (j : J) : Task V k :=
  {task j with tag := fun c v =>
    ((tags j (order.symm c).1 v).filter fun a => z a = (order.symm c).2).card}

omit [Fintype V] [Fintype I] [Fintype W] [Fintype J] in
lemma retag_count (task : J → Task V k) (tags : J → W → V → Finset I)
    (order : W × Bool ≃ Fin k) (z : I → Bool) (j : J) (i : W) (b : Bool) (v : V) :
    (retag task tags order z j).tag (order (i,b)) v =
      ((tags j i v).filter fun a => z a = b).card := by
  simp [retag]

omit [Fintype V] [Fintype I] [Fintype W] [Fintype J] in
lemma retag_matches
    (hl : ∀ i v e, e ∈ tags j i v → (f e = true ↔ v ∈ (task j).A))
    (hr : ∀ i v e, e ∈ tags j i v → (f e = false ↔ v ∈ (task j).B))
    (order : W × Bool ≃ Fin k) (z : I → Bool) :
    Matches (retag task tags order z j) tags j order f z :=
  ⟨fun _ _ _ => retag_count _ _ _ _ _ _ _ _,hl,hr⟩

omit [Fintype V] [Fintype I] [Fintype J] in
lemma retag_total (task : J → Task V k) (tags : J → W → V → Finset I)
    (order : W × Bool ≃ Fin k) (z : I → Bool) (j : J) (v : V) :
    ∑ c, (retag task tags order z j).tag c v = ∑ i, (tags j i v).card := by
  rw [← Equiv.sum_comp order,Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => ?_
  simp only [retag_count,Fintype.sum_bool,card_filter,← sum_add_distrib]
  refine Eq.trans (sum_congr rfl (g := fun _ => 1) ?_) (by simp)
  intro e _
  cases he : z e <;> simp

variable {U : Type u} [Fintype U] {P : U → J} {group : U → W} {Z : Finset (W × V)}
    {Q : Finset (Option U)} {p : W × V → W × V → Bool} {q t : ℝ} {X : Finset V}
    {L : W → SimpleGraph V} {F : W → Bool → SimpleGraph V} {A : Input (W × V) I U}

omit [Fintype V] [Fintype W] in
lemma Groups.count (h : Groups A tags P group large)
    (z : I → Bool) (i : W) (v : V) (b : Bool) :
    (∑ j, ((tags j i v).filter fun e => z e = b).card) ≤
      (univ.filter fun e => (A.place e).1 = (i,v) ∧ z e = b).card := by
  let R (j) := (tags j i v).filter fun e => z e = b
  have hh : (↑(univ : Finset J) : Set J).PairwiseDisjoint R := by
    intro j _ l _ hn
    exact disjoint_left.mpr fun e he he' =>
      hn (h.distinct _ _ _ _ _ _ _ (mem_filter.mp he).1 (mem_filter.mp he').1).1
  rw [← card_biUnion hh]
  refine card_le_card fun e he => ?_
  obtain ⟨j,_,he⟩ := mem_biUnion.mp he
  exact mem_filter.mpr ⟨mem_univ _,h.atVertex _ _ _ _ (mem_filter.mp he).1,(mem_filter.mp he).2⟩

lemma Result.fits (h : Result L A tags p P w Z Q d k q t β ε task X F z)
    (hg : Groups A tags P group large) (order : W × Bool ≃ Fin k)
    (c : Fin k) (v : V) :
    (F (order.symm c).1 (order.symm c).2).degree v +
      (∑ j, (retag task tags order z j).tag c v) ≤ 2 :=
  le_trans (Nat.add_le_add_left (hg.count z _ _ _) _) (h.capacity _ _ _)

end LinearArboricity.Terminal.Project
