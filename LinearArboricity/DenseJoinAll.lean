import LinearArboricity.DenseJoin

/-! Simultaneous construction of all paired walks, v44 §5.3. -/

open scoped Classical
open Finset

namespace LinearArboricity.Dense.Template

universe u

variable {V : Type u} [Fintype V] {U : Finset V} {q m n : ℕ} [NeZero n] {H : SimpleGraph V}
  {F : Fin q → SimpleGraph V} {T I : Fin q → Finset V} {μ : ℝ}
  {f : Frame U q n} {ω : Placement n} {Q : Finset (Cell n)}
  {E : Type*} {A : Finset E} {u : E → Cursor n} {j : E → Ink n} {p : E → E}
  {M : WalkMarks n} {t d K b : ℕ} {r : Line n → ℕ}

def Connectable (A : Finset E) (p : E → E) (u : E → Cursor n) (j : E → Ink n) :=
  ∀ a ∈ A, (u a).ink.1 ≠ (j a).1 ∧ ∃ k, k ≤ 65 ∧
    Connection (u a).ink (j a) (u (p a)).ink (u a).layer (u (p a)).layer k

theorem Connectable.realize (h : Connectable A p u j) (hp : PairsOn A p) (hu : Active M A u)
    (hs : Balanced H f T I F m μ ω) (hw : m = 2 * n) (hb : WalkBudget Q m t d K)
    (hm : WalkMarks.Bounds Q t b r M) (hk : b + 65 * A.card ≤ K)
    (hc : ∀ l, r l + leftCost A u j l ≤ d) :
    ∃ N, LinkedAll ω t p u j A M N ∧ WalkMarks.Bounds Q t K (fun _ => d) N := by
  induction A using Finset.strongInductionOn generalizing M b r with
  | _ A ih =>
    rcases A.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
    · exact ⟨M, .done, hm.mono (by omega) (fun l => (Nat.le_add_right _ _).trans (hc l))⟩
    obtain ⟨hi, k, hk', hh⟩ := h a ha
    have hl := withoutPair_lt ha p
    have hn := card_lt_card hl
    have hr (l) := (leftCost_bound ha hk' p u j r l).trans (hc l)
    have hpa := (hp a ha).1
    obtain ⟨N, hlk, hs', hm'⟩ := hh.realize hi hs hw hb hm (by omega)
      (fun l => (Nat.le_add_right _ _).trans (hr l)) (hu.pending _ ha)
      (hu.pending _ hpa) (hu.different _ ha _ hpa (hp a ha).2.1.symm)
    obtain ⟨O, ho, ho'⟩ := ih _ hl (fun x hx => h _ (hl.1 hx)) (withoutPair_pairs hp ha)
      (hu.after hp ha hs') hm' (by omega) hr
    exact ⟨O, .next ha hp hu hlk ho, ho'⟩

end LinearArboricity.Dense.Template
