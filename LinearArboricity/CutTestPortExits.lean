import LinearArboricity.CutTestPortFrequency
import LinearArboricity.CutTestPortPathFamily

/-!
Test a fixed number of exits for connected small families. No test
for a disconnected family is needed. A retained exit of either piece
of a separated union is a retained exit of the whole family.
-/

open Finset SimpleGraph Real
open scoped Classical

namespace LinearArboricity.Cycles.StageRanks

open LinearArboricity.Scale Body Fragments

variable {V Y I : Type*} [Fintype V] [Fintype I] [Fintype Y] {k d : ℕ}
    {M : SimpleGraph V} {R : I → Fin k → Y → Finset V}
    {T : I → Payment.Task Y k} {q t : ℝ} {e : Sym2 V} {i : I} {c : Fin k}
    {P : Finset I → Prop} {L : Sym2 V → Prop} {A B : Finset I}

def inside (R : I → Fin k → Y → Finset V) (c : Fin k) (A : Finset I) (x : V) :=
  ∃ i ∈ A, ∃ v, x ∈ R i c v

noncomputable def exits (M : SimpleGraph V) (R : I → Fin k → Y → Finset V)
    (L : Sym2 V → Prop) (c : Fin k) (A : Finset I) :=
  M.edgeFinset.filter fun e ↦ (∃ x ∈ e, inside R c A x) ∧ (L e ∨ ∃ y ∈ e, ¬ inside R c A y)

abbrev ConnectedCase (M : SimpleGraph V) (R : I → Fin k → Y → Finset V) (P : Finset I → Prop) :=
  {z : Fin k × Finset I // z.2.Nonempty ∧ P z.2 ∧ Linked (meet (reaches M R)) z.2}

structure ExitSupply (M : SimpleGraph V) (R : I → Fin k → Y → Finset V)
    (L : Sym2 V → Prop) (P : Finset I → Prop) (d : ℕ) : Prop where
  sub : ∀ A B, A ⊆ B → P B → P A
  size : ∀ A, P A → (A.card:ℝ) ≤ L2 d ^ 25
  many : ∀ c (A : Finset I), A.Nonempty → P A → (d:ℝ)/L2 d^230 ≤ (exits M R L c A).card

lemma exit_incident (he : e ∈ exits M R L c A) :
    ∃ i ∈ A, e ∈ reaches M R i := by
  obtain ⟨he,⟨x,hx,i,hi,v,hv⟩,_⟩ := mem_filter.mp he
  exact ⟨i,hi,mem_filter.mpr ⟨he,x,hx,mem_filter.mpr ⟨mem_univ _,c,v,hv⟩⟩⟩

lemma meet_of_point {Z J : Type*} [Fintype J] {W : J → Finset Z} {u v : J} {x : Z}
    (hu : x ∈ W u) (hv : x ∈ W v) : v ∈ meet W u :=
  mem_filter.mpr ⟨mem_univ _,x,hu,hv⟩

lemma exits_mono (c : Fin k) (h : ∀ i ∈ A, ∀ j ∈ B, j ∉ meet (reaches M R) i) :
    exits M R L c A ⊆ exits M R L c (A ∪ B) := by
  intro e he
  obtain ⟨i,hi,hi'⟩ := exit_incident he
  obtain ⟨he,⟨x,hx,i',hi'',v,hv⟩,hh⟩ := mem_filter.mp he
  refine mem_filter.mpr ⟨he,⟨x,hx,i',mem_union_left _ hi'',v,hv⟩,hh.imp_right ?_⟩
  rintro ⟨y,hy,hn⟩
  refine ⟨y,hy,?_⟩
  rintro ⟨j,hj,u,hu⟩
  rcases mem_union.mp hj with hj|hj
  · exact hn ⟨j,hj,u,hu⟩
  · exact h i hi j hj (meet_of_point hi'
      (mem_filter.mpr ⟨he,y,hy,mem_filter.mpr ⟨mem_univ _,c,u,hu⟩⟩))

lemma ExitSupply.extend (a : ExitSupply M R L P d) (f : V → Bool) (z : ℝ)
    (h : ∀ e : ConnectedCase M R P,
      z ≤ ((markedPairs (exits M R L e.val.1 e.val.2) f).card:ℝ))
    (c : Fin k) (A : Finset I) (ha : A.Nonempty) (hp : P A) :
    z ≤ ((markedPairs (exits M R L c A) f).card:ℝ) := by
  let Q (B : Finset I) := B.Nonempty → z ≤ ((markedPairs (exits M R L c B) f).card:ℝ)
  have he : Q A := by
    apply all_linked (R := meet (reaches M R)) Q (by simp [Q])
    · intro B D _ hi hb hd hn
      rcases B.eq_empty_or_nonempty with rfl|hb'
      · rw [empty_union] at hn ⊢
        exact hd hn
      · exact (hb hb').trans (Nat.cast_le.mpr (card_le_card
          (filter_subset_filter _ (exits_mono c hi))))
    · intro B hs hn hl _
      exact h ⟨(c,B),hn,a.sub _ _ hs hp,hl⟩
  exact he ha

end LinearArboricity.Cycles.StageRanks
