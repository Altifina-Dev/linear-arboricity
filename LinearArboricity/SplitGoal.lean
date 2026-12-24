import LinearArboricity.ChooseSplit
import LinearArboricity.CoinMargins

/-! Composition of the ordinary requirements imposed alongside the
witness sums. Each family is charged its own column allowance. -/

open Finset Real SimpleGraph
open scoped Classical

namespace LinearArboricity.Splitting
open LocalLemma Sampling Potential

universe u

variable {J V I : Type u} [Fintype J] [Fintype V] [Fintype I] {G : SimpleGraph V}
    {E : Finset (Sym2 V)} {x p α σ b : ℝ} {τ : Bool → ℝ} {s g : ℕ}

def Goal (x p : ℝ) (P : (J → Bool) → Prop) (c : ℝ) : Prop :=
  ∃ (I : Type u) (_ : Fintype I) (R : I → Finset J) (W : I → J → ℝ) (v : I → ℝ),
    (∀ i, Test (x^60) (R i) (W i) (v i)) ∧
    (∀ i, ((R i).card : ℝ) ≤ rowLimit x) ∧
    (∀ j, ((univ.filter fun i => j ∈ R i).card : ℝ) ≤ c) ∧
    ∀ z, Satisfies p R W v z → P z

variable {P Q : (J → Bool) → Prop} {c d : ℝ}

omit [Fintype J] in
theorem Goal.and (h : Goal x p P c) (k : Goal x p Q d) :
    Goal x p (fun z => P z ∧ Q z) (c+d) := by
  obtain ⟨I,fI,R,W,v,ht,hr,hc,hP⟩ := h
  obtain ⟨I',fI',R',W',v',ht',hr',hc',hQ⟩ := k
  refine ⟨I ⊕ I',inferInstance,Sum.elim R R',Sum.elim W W',Sum.elim v v',
    Sum.rec ht ht',Sum.rec hr hr',?_,?_⟩
  · intro j
    have he : (univ.filter fun i => j ∈ Sum.elim R R' i).card =
        (univ.filter fun i => j ∈ R i).card + (univ.filter fun i => j ∈ R' i).card := by
      simp [card_filter,Fintype.sum_sum_type,-sum_boole]
    rw [he,Nat.cast_add]
    exact add_le_add (hc j) (hc' j)
  · intro z hz
    exact ⟨hP z fun i => hz (.inl i),hQ z fun i => hz (.inr i)⟩

omit [Fintype J] in
theorem Goal.imp (h : Goal x p P c) (k : ∀ z, P z → Q z) : Goal x p Q c := by
  obtain ⟨I,fI,R,W,v,ht,hr,hc,hP⟩ := h
  exact ⟨I,fI,R,W,v,ht,hr,hc,fun z hz => k z (hP z hz)⟩

theorem Parent.start (h : Parent G E s g x α p b σ τ) {P : (Sym2 V → Bool) → Prop}
    (k : Goal x p P c) (hc : c ≤ colLimit x) :
    ∃ z, First G E s g x α b τ z ∧ P z := by
  obtain ⟨I,fI,R,W,v,ht,hr,hd,hP⟩ := k
  obtain ⟨z,hz,hs⟩ := h.flexible (R := R) (W := W) (v := v)
    ⟨ht,hr,fun j => (hd j).trans hc⟩
  exact ⟨z,hz,hP z hs⟩

theorem Parent.finish (h : Parent G E s g x α p b σ τ) {P : (Sym2 V → Bool) → Prop}
    (k : Goal x α P c) (hc : c ≤ colLimit x)
    {z : Sym2 V → Bool} (ha : First G E s g x α b τ z) (M : Finset (Sym2 V)) :
    ∃ u, Second G E M s g x b τ z u ∧ P u := by
  obtain ⟨I,fI,R,W,v,ht,hr,hd,hP⟩ := k
  obtain ⟨u,hu,hs⟩ := h.assign (R := R) (W := W) (v := v)
    ⟨ht,hr,fun j => (hd j).trans hc⟩ ha M
  exact ⟨u,hu,hP u hs⟩

end LinearArboricity.Splitting
