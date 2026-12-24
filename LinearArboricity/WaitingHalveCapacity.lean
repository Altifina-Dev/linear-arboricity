import LinearArboricity.WaitingHalveRoom

/-! Adding the ordinary slots gives space for all real incidences
and tags in a group. Distinctness bounds the family multiplicity. -/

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

lemma Within.space {X U : Type*} [Fintype X] {D : Input X I U} {H : SimpleGraph X}
    {T : Finset X} {p : X → X → Bool} {loc : I → X}
    (h : Within D H T p c) (hp : ∀ i, (D.place i).1 = loc i) :
    Space H loc c := by
  intro v
  have he := D.total H T p v
  simp only [hp] at he
  unfold pile
  rw [← he]
  refine (sum_le_sum (s := univ) (fun b _ => h (v,b))).trans ?_
  rw [Fintype.sum_bool]
  by_cases hv : v ∈ T <;> simp [quota,hv]
  omega

omit [Fintype W] [Fintype J] [Fintype V] in
lemma mark_pile (hp : ∀ j i v e, e ∈ tags j i v → loc e = (i,v)) (i : W) (v : V)
    (B : Finset J) :
    (marked tags B i v).card ≤ (pile loc (i,v)).card :=
  card_le_card (marked_sub hp)

lemma Space.total (h : Space (sheets L) loc c) (hu : Distinct tags)
    (hp : ∀ j i v e, e ∈ tags j i v → loc e = (i,v)) (i : W) (v : V) :
    ∑ j, ((tags j i v).card:ℝ) ≤ 2*c := by
  have ht := (mark_pile hp i v univ).trans ((Nat.le_add_left _ _).trans (h (i,v)))
  rw [marked_count hu] at ht
  exact_mod_cast ht

lemma Space.room (h : Space (sheets L) loc c) (hu : Distinct tags)
    (hp : ∀ j i v e, e ∈ tags j i v → loc e = (i,v))
    (ht : ∀ j i v, v ∉ verts (task j).J → tags j i v = ∅) :
    Room tags task c :=
  ⟨h.total hu hp,ht⟩

omit [Fintype W] [Fintype I] in
lemma branch_out (ht : Room tags task c) (z : I → Bool) :
    ∀ j i v, v ∉ verts (task j).J → branchTags tags z j i v = ∅ := by
  rintro j ⟨i,b⟩ v hv
  simp [branchTags,ht.tags j i v hv]

end LinearArboricity.Terminal.Project
