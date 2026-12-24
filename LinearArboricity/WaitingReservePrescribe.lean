import LinearArboricity.WaitingReserveTotals

/-! Coding each prescribed half as a possible random outcome, then
retaining exactly the matching positive-score vertices. -/

open Real Finset SimpleGraph
open scoped Classical

namespace LinearArboricity.Terminal.Project
open Payment Fragments Links Scale Body Scores Directions

universe u

variable {V J W : Type u} [Fintype W] [Fintype J] [Fintype V]
    {I : Type*} [Fintype I] {G : SimpleGraph V} {k d K c : ℕ} {task : J → Task V k}
    {limit q t low η : ℝ} {L : W → SimpleGraph V} {tags : J → W → V → Finset I}
    {loc : I → W × V} {i : W} {B : Finset J} {v : V}

variable {z : Query W G task d limit → W × V → Half c}
    {y : W × V → Bool × Half c} {n : Numbering (sheets L) loc c}

def Prescribed (n : Numbering (sheets L) loc c) (tags : J → W → V → Finset I)
    (z : Query W G task d limit → W × V → Half c) :=
  ∀ (i : W) (B : Qualified G task d limit) (v : V), 0 < reward L tags d c B.val i v →
    Desired n (i,v) ((exitsAlong L tags d B.val i v).image (Prod.mk i))
      (marked tags B.val i v) (z (i,B) (i,v))

omit [Fintype W] [Fintype I] [Fintype J] [Fintype V] in
lemma pin_mk (i : W) : Function.Injective (Prod.mk i : V → W × V) :=
  fun _ _ he => (Prod.mk.inj he).2

lemma prescribe (n : Numbering (sheets L) loc c)
    (h : ∀ j i v e, e ∈ tags j i v → loc e = (i,v)) (limit : ℝ) :
    ∃ z : Query W G task d limit → W × V → Half c, Prescribed n tags z := by
  have he (i : W) (B : Qualified G task d limit) (v : V) :
      ∃ A : Half c, 0 < reward L tags d c B.val i v →
        Desired n (i,v) ((exitsAlong L tags d B.val i v).image (Prod.mk i))
          (marked tags B.val i v) A := by
    by_cases hp : 0 < reward L tags d c B.val i v
    · obtain ⟨A,hA⟩ := n.desired (exits_sub L tags d B.val i v) (marked_sub (B := B.val) h)
        (by rwa [card_image_of_injective _ (pin_mk i)])
      exact ⟨A,fun _ => hA⟩
    · exact ⟨(half_nonempty c).some,fun hh => (hp hh).elim⟩
  choose A hA using he
  exact ⟨fun a x => A a.1 a.2 x.2,hA⟩

noncomputable def chosenSample (L : W → SimpleGraph V) (tags : J → W → V → Finset I)
    (z : Query W G task d limit → W × V → Half c) (y : W × V → Bool × Half c)
    (i : W) (B : Qualified G task d limit) :=
  (present tags i B.val).filter fun v =>
    0 < reward L tags d c B.val i v ∧ y (i,v) = (true,z (i,B) (i,v))

lemma Prescribed.score (h : Prescribed n tags z) (y : W × V → Bool × Half c)
    (i : W) (B : Qualified G task d limit) :
    sample (initial tags (i,B)) (valueAt L tags c (i,B)) (z (i,B)) y =
      ∑ v ∈ chosenSample L tags z y i B, localScore tags (n.part y) B.val i v := by
  rw [sample,initial,sum_image (pin_mk _).injOn,chosenSample,sum_filter]
  refine sum_congr rfl fun v _ => ?_
  by_cases hy : y (i,v) = (true,z (i,B) (i,v))
  · by_cases hp : 0 < reward L tags d c B.val i v
    · simp only [hy,if_true,and_true,hp,valueAt,selected]
      have he := ((h i B v hp y hy).2).symm
      rw [card_image_of_injective _ (pin_mk _)] at he
      exact he
    · simp [hy,valueAt,selected,Nat.eq_zero_of_not_pos hp]
  · simp [hy]

lemma Prescribed.saved (h : Prescribed n tags z) (ht : Room tags task c)
    (hy : ∀ a, low ≤ sample (initial tags a) (valueAt L tags c a) (z a) y) :
    Saved L tags (SparsePaths.activated y) (n.side y) (n.part y) (chosenSample L tags z y) low := by
  refine ⟨?_,?_,fun i B => (hy (i,B)).trans_eq (h.score y i B),?_⟩
  · intro i B v hv
    exact mem_filter.mpr ⟨mem_univ _,by rw [(mem_filter.mp hv).2.2]⟩
  · exact fun _ _ => (filter_subset _ _).trans (present_sub ht _ _)
  · intro i B v hv u hu
    obtain ⟨_,hp,hy⟩ := mem_filter.mp hv
    exact (h i B v hp y hy).1 _ (mem_image.mpr ⟨u,mem_filter.mpr ⟨mem_univ _,hu⟩,rfl⟩)

end LinearArboricity.Terminal.Project
