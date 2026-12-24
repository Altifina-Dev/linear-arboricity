import LinearArboricity.FullLastCarry

/-! A socket records which parent it came from. -/

open Finset SimpleGraph Real
open scoped Classical

namespace LinearArboricity.Channel
open Payment Fragments Scale Splitting Transfer Potential Sockets

universe u

variable {V : Type u} [Fintype V] {b : Setup V} {i : b.Time} {s : Position b i.val}
    {A : Finset (Finset V)} {D : b.Tasks i} {k r n y m z c : ℕ}
    {I U : Type u} [Fintype I] [Fintype U]
    {σ : Spec V} {S : Bag V} {R : I → Bag V}

variable {J : Type u} {H : I → SimpleGraph V} {C : I × Bool → SimpleGraph V}
    {l : Labels U J I V} {w : U → Bool}

structure Located {I : Type*} (σ : Spec V) (S : Bag V) (R : I → Bag V)
    (H : I → SimpleGraph V) (n : I → V → ℕ) (k : ℕ) : Prop
    extends Distribution S R where
  separate : ∀ j, Separate σ (R j)
  fits : ∀ j v, (H j).degree v + n j v + (row σ (R j) v).card ≤ 2*k

omit [Fintype I] in
lemma Located.split {N : I → V → ℕ} {M : I × Bool → V → ℕ}
    (h : Located σ S R H N (2*k))
    (hf : ∀ j v, (C j).degree v + M j v ≤ 2*k)
    (hd : ∀ j v, (C (j,false)).degree v + (C (j,true)).degree v ≤ (H j).degree v)
    (hn : ∀ j v, M (j,false) v + M (j,true) v ≤ N j v) :
    ∃ Q : I × Bool → Bag V, Located σ S Q C M k ∧ ∀ j, Q j ⊆ R j.1 := by
  obtain ⟨hR,hs,hh⟩ := h
  let f (j : I) (t : Bool) (v : V) := 2*k - ((C (j,t)).degree v + M (j,t) v)
  have hc (j v) : (row σ (R j) v).card ≤ ∑ t, f j t v := by
    rw [Fintype.sum_bool]
    unfold f
    have := hh j v
    have := hd j v
    have := hn j v
    omega
  choose Q hQ ht hu using fun j => Sockets.fill (hs j) (hc j)
  refine ⟨_,⟨hR.map hQ,fun j => ht _ j.2,?_⟩,fun j => (hQ j.1).sub j.2⟩
  rintro ⟨j,t⟩ v
  have hl := hu j t v
  have := hf (j,t) v
  unfold f at hl
  change (C (j,t)).degree v + M (j,t) v + (row σ (Q j t) v).card ≤ 2*k
  omega

omit [Fintype I] in
lemma Located.branch (h : Located σ S R H (marks l) (2*k))
    (hf : Turn.Capacity (l.branch w) C k)
    (hs : ∀ j, C j ≤ H j.1)
    (hu : ∀ j x y, (C (j,false)).Adj x y → ¬(C (j,true)).Adj x y) :
    ∃ Q : I × Bool → Bag V, Located σ S Q C (marks (l.branch w)) k ∧ ∀ j, Q j ⊆ R j.1 := by
  refine h.split hf ?_ (fun j v => (marks_branch l w j v).le)
  intro j x
  have ha (j : I × Bool) : (C j).neighborFinset x ⊆ (H j.1).neighborFinset x :=
    fun _ hy => (mem_neighborFinset _ _ _).mpr (hs j ((mem_neighborFinset _ _ _).mp hy))
  have hd : Disjoint ((C (j,false)).neighborFinset x) ((C (j,true)).neighborFinset x) :=
    disjoint_left.mpr fun y h₁ h₂ =>
      hu j x y ((mem_neighborFinset _ _ _).mp h₁) ((mem_neighborFinset _ _ _).mp h₂)
  rw [← card_neighborFinset_eq_degree,← card_neighborFinset_eq_degree,
    ← card_neighborFinset_eq_degree,← card_union_of_disjoint hd]
  exact card_le_card (union_subset (ha _) (ha _))


end LinearArboricity.Channel
