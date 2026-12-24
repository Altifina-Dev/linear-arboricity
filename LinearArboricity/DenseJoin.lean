import LinearArboricity.DenseConnect

/-! Processing the paired requests in an arbitrary order. A bound on
the charge still to come from the remaining requests is enough for the
next connection, regardless of earlier choices. -/

open scoped Classical
open Finset

namespace LinearArboricity.Dense.Template

variable {E : Type*} {n : ℕ} {u : E → Cursor n} {j : E → Ink n}
    {M N : WalkMarks n} {A : Finset E} {p : E → E} {a : E}

noncomputable def withoutPair (A : Finset E) (p : E → E) (a : E) := (A.erase a).erase (p a)

lemma mem_withoutPair {x : E} : x ∈ withoutPair A p a ↔ x ≠ p a ∧ x ≠ a ∧ x ∈ A :=
  mem_erase.trans (and_congr_right (fun _ => mem_erase))

lemma withoutPair_subset (A : Finset E) (p : E → E) (a : E) : withoutPair A p a ⊆ A :=
  fun _ h => (mem_withoutPair.mp h).2.2

lemma withoutPair_lt (ha : a ∈ A) (p : E → E) : withoutPair A p a ⊂ A :=
  ⟨withoutPair_subset _ _ _, fun hh => (mem_withoutPair.mp (hh ha)).2.1 rfl⟩

lemma withoutPair_pairs (hp : PairsOn A p) (ha : a ∈ A) : PairsOn (withoutPair A p a) p := by
  intro b hb
  obtain ⟨hne, hn, hb⟩ := mem_withoutPair.mp hb
  obtain ⟨he, hu, hi⟩ := hp b hb
  refine ⟨mem_withoutPair.mpr ⟨?_, ?_, he⟩, hu, hi⟩
  · intro hh
    exact hn (hi.symm.trans ((congrArg p hh).trans (hp a ha).2.2))
  · intro hh
    exact hne (hi.symm.trans (congrArg p hh))

lemma Active.after (h : Active M A u) (hp : PairsOn A p) (ha : a ∈ A)
    (hs : Preserved M N (u a) (u (p a))) : Active N (withoutPair A p a) u := by
  refine ⟨?_, fun _ hx _ hy => h.different _ (withoutPair_subset _ _ _ hx)
    _ (withoutPair_subset _ _ _ hy)⟩
  intro b hb
  obtain ⟨hne, hn, hb⟩ := mem_withoutPair.mp hb
  exact hs _ (h.pending b hb) (h.different _ ha _ hb hn.symm)
    (h.different _ (hp a ha).1 _ hb hne.symm)

def fixedWalk (u : E → Cursor n) (j : E → Ink n) (l : Line n) (a : E) :=
  (u a).ink.2 = l.2 ∨ (j a).2 = l.2

noncomputable def leftCost (A : Finset E) (u : E → Cursor n) (j : E → Ink n) (l : Line n) :=
  65 * (A.filter (fixedWalk u j l)).card

lemma leftCost_bound {k : ℕ} (ha : a ∈ A) (hk : k ≤ 65)
    (p : E → E) (u : E → Cursor n) (j : E → Ink n) (r : Line n → ℕ) (l : Line n) :
    walkCost r (u a).ink (j a) k l + leftCost (withoutPair A p a) u j l ≤
      r l + leftCost A u j l := by
  have hh := filter_subset_filter (fixedWalk u j l) (withoutPair_subset A p a)
  unfold walkCost leftCost
  split
  · have hs : (withoutPair A p a).filter (fixedWalk u j l) ⊂ A.filter (fixedWalk u j l) :=
      ⟨hh, fun he => (mem_withoutPair.mp (mem_filter.mp
        (he (mem_filter.mpr ⟨ha, ‹_›⟩))).1).2.1 rfl⟩
    have := card_lt_card hs
    omega
  · have := card_le_card hh
    omega

inductive LinkedAll [NeZero n] (ω : Placement n) (t : ℕ) (p : E → E)
    (u : E → Cursor n) (j : E → Ink n) :
    Finset E → WalkMarks n → WalkMarks n → Prop
  | done {M : WalkMarks n} : LinkedAll ω t p u j ∅ M M
  | next {A : Finset E} {M N O : WalkMarks n} {a : E} :
      a ∈ A → PairsOn A p → Active M A u →
      Linked ω t M (u a) (j a) (u (p a)) N →
      LinkedAll ω t p u j (withoutPair A p a) N O → LinkedAll ω t p u j A M O

end LinearArboricity.Dense.Template
