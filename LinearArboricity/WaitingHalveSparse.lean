import LinearArboricity.WaitingHalveResidual

/-! A sequence after halving stays inside a single sheet. Forgetting
the new child index identifies its internal activated vertices with
a subset of those before halving. -/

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

variable {C : W → Bool → SimpleGraph V} {l : ℕ}

open Sequence Free.Slots

omit [Fintype W] [Fintype V] in
lemma fixed_sheet (P : Sequence (sheets L)) (j : ℕ) (hj : j ≤ P.len) :
    (P.atV j).1 = (P.atV 0).1 := by
  induction j with
  | zero => rfl
  | succ j ih => exact (P.adj j hj).1.symm.trans (ih (by omega))

omit [Fintype W] [Fintype V] in
lemma forget_inj (P : Sequence (sheets (nextGraph C))) {i j : ℕ}
    (hi : i ≤ P.len) (hj : j ≤ P.len) (he : forget (P.atV i) = forget (P.atV j)) :
    P.atV i = P.atV j :=
  Prod.ext ((fixed_sheet P i hi).trans (fixed_sheet P j hj).symm) (congrArg (fun x : W × V => x.2) he)

def projectPath (hs : ∀ i b, C i b ≤ L i) (P : Sequence (sheets (nextGraph C))) :
    Sequence (sheets L) where
  len := P.len
  atV j := forget (P.atV j)
  adj j hj := ⟨congrArg (fun i : W × Bool => i.1) (P.adj j hj).1,hs _ _ (P.adj j hj).2⟩
  simple _ _ hi hi' hj he := P.simple _ _ hi hi' hj (forget_inj P hi'.le hj he)

lemma path_inter {X : Type*} {H : SimpleGraph X} {P : Sequence H} {U : Finset X} {x : X} :
    x ∈ P.inside ∩ U ↔ (∃ i, 0 < i ∧ i < P.len ∧ P.atV i = x) ∧ x ∈ U := by
  simp [Sequence.inside, and_assoc]

theorem sparse_next (h : Sparse (sheets L) T l) (hs : ∀ i b, C i b ≤ L i) :
    Sparse (sheets (nextGraph C)) (duplicate T) l := by
  intro P hp
  refine le_trans (card_le_card_of_injOn forget ?_ ?_) (h (projectPath hs P) hp)
  · intro x hx
    obtain ⟨⟨j,hj,hj',rfl⟩,ht⟩ := path_inter.mp hx
    exact path_inter.mpr ⟨⟨j,hj,hj',rfl⟩,(mem_filter.mp ht).2⟩
  · intro x hx y hy he
    obtain ⟨i,_,hi,rfl⟩ := (path_inter.mp hx).1
    obtain ⟨j,_,hj,rfl⟩ := (path_inter.mp hy).1
    exact forget_inj P hi.le hj.le he

end LinearArboricity.Terminal.Project
