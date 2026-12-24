import LinearArboricity.WaitingSideCost

/-! Counting restricted links. At a large hub, send each restricted
link to the edge of a charged end in the link. -/

open Finset
open scoped Classical

namespace LinearArboricity.Terminal.Links
open Signs

variable {V E : Type*} {g : Ends E V} {c : Ends E Bool}
    {X Y S R F : Finset E} {r : ℕ} {u v : V} {e f : E} {s : E → Bool}
    {hub : V → Prop} {a : E → Bool}

def charged (X : Finset E) (a : E → Bool) (d : Dart E) := d.1 ∈ X ∧ d.2 = a d.1

variable (h : ∀ v, hub v → ∑ e ∈ S, contribution g c v e (s e) = 0)
    (x : V → (from_signs g c S s hub h).Choice)

noncomputable def limited (L : ℝ) (X : Finset E) (a : E → Bool) (v : V) :=
  univ.filter fun i : PositiveAt h v => (degree g S v : ℝ) < L ∨
    charged X a i.val ∨ charged X a (mate h x v i).val

lemma tail_left (hv : hub v) (i : PositiveAt h v) : tail g i.val = v := by
  have hh := i.property
  simp only [from_signs,hv,if_true,endsAt,mem_filter] at hh
  exact hh.1.2

lemma tail_right (hv : hub v) (i : PositiveAt h v) : tail g (mate h x v i).val = v := by
  have hh := (mate h x v i).property
  simp only [from_signs,hv,if_true,endsAt,mem_filter] at hh
  exact hh.1.2

lemma pair_unique_index {i j : PositiveAt h v} {d : Dart E}
    (hi : d = i.val ∨ d = (mate h x v i).val)
    (hj : d = j.val ∨ d = (mate h x v j).val) : i = j := by
  let W := from_signs g c S s hub h
  rcases hi with hi | hi <;> rcases hj with hj | hj
  · exact Subtype.ext (hi.symm.trans hj)
  · exact False.elim (disjoint_left.mp (W.disjoint v) (show d ∈ W.left v from hi.symm ▸ i.property)
      (hj.symm ▸ (mate h x v j).property))
  · exact False.elim (disjoint_left.mp (W.disjoint v) (show d ∈ W.left v from hj.symm ▸ j.property)
      (hi.symm ▸ (mate h x v i).property))
  · exact (mate h x v).injective (Subtype.ext (hi.symm.trans hj))

lemma limited_large (hv : hub v) {L : ℝ} (hd : L ≤ degree g S v)
    (X : Finset E) (a : E → Bool) :
    (limited h x L X a v).card ≤ (X.filter fun e => g e (a e) = v).card := by
  let D (i : PositiveAt h v) := if charged X a i.val then i.val else (mate h x v i).val
  have he (i) (hi : i ∈ limited h x L X a v) : charged X a (D i) := by
    have hh := ((mem_filter.mp hi).2).resolve_left (not_lt.mpr hd)
    unfold D
    split
    · assumption
    · next hu => exact hh.resolve_left hu
  have hh (i) : D i = i.val ∨ D i = (mate h x v i).val := by unfold D; split <;> simp
  refine card_le_card_of_injOn (fun i => (D i).1) ?_ ?_
  · intro i hi
    refine mem_filter.mpr ⟨(he i hi).1,?_⟩
    rw [← (he i hi).2]
    change tail g (D i) = v
    rcases hh i with hu|hu
    · rw [hu,tail_left h hv]
    · rw [hu,tail_right h x hv]
  · intro i hi j hj hu
    change (D i).1 = (D j).1 at hu
    have heq : D i = D j := Prod.ext hu (by rw [(he i hi).2,(he j hj).2,hu])
    exact pair_unique_index h x (hh i) (heq.symm ▸ hh j)

lemma limited_bound (hv : hub v) {L : ℝ} (hl : 2 ≤ L)
    (hX : (X.filter fun e => g e (a e) = v).card ≤ 2) :
    ((limited h x L X a v).card : ℝ) ≤ L := by
  by_cases hd : L ≤ degree g S v
  · exact le_trans (by exact_mod_cast ((limited_large h x hv hd X a).trans hX)) hl
  · have hh := card_le_univ (limited h x L X a v)
    unfold PositiveAt at hh
    rw [Fintype.card_coe] at hh
    have ht := count_left hub h hv
    exact (Nat.cast_le.mpr (show (limited h x L X a v).card ≤ degree g S v by omega)).trans
      (le_of_not_ge hd)

end LinearArboricity.Terminal.Links
