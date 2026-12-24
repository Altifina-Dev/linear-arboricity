import LinearArboricity.CutTransferThread

/-! The two settings of one switch exchange its outputs and never leave an internal cycle. -/

open Finset Equiv
open scoped Classical

namespace LinearArboricity.Cut.Router

variable {I U : Type*} [Fintype I] {k : ℕ} {a b : I} {p : Perm I}

variable {n : ℕ}

def shift (s : Bool) (j : ℕ) := if s then j+1 else j+2

def wrap (hn : 2 ≤ n) (j : ℕ) : Fin n := ⟨j%n, Nat.mod_lt _ (by omega)⟩

theorem wrap_small (hn : 2 ≤ n) {j : ℕ} (hj : j < n) :
    wrap hn j = ⟨j,hj⟩ := Fin.ext (Nat.mod_eq_of_lt hj)

theorem thread_color (hn : 2 ≤ n) (he : n % 2 = 0)
    (s : Bool) (f : Fin n → Bool)
    (h : ∀ i : Fin n, 2 ≤ i.val → f i = f (wrap hn (shift s i.val))) :
    ∀ j, 2 ≤ j → j ≤ n+1 → (s = true → j ≤ n) →
      f (wrap hn j) = f (wrap hn (if s then 0 else j%2)) := by
  intro j hj hu ht
  generalize hd : n + 1 - j = d
  induction d using Nat.strong_induction_on generalizing j with
  | h d ih =>
    by_cases hlt : j < n
    · have h₁ : 2 ≤ shift s j := by unfold shift; split <;> omega
      have h₂ : shift s j ≤ n+1 := by cases s <;> simp [shift] <;> omega
      have h₃ : s = true → shift s j ≤ n := by rintro rfl; simp [shift]; omega
      have h₄ : n+1-shift s j < d := by cases s <;> simp [shift] <;> omega
      rw [wrap_small hn hlt, h ⟨j,hlt⟩ hj]
      change f (wrap hn (shift s j)) = _
      rw [ih _ h₄ _ h₁ h₂ h₃ rfl]
      cases s <;> simp [shift]
    · rcases (by omega : j = n ∨ j = n+1) with rfl | rfl
      · cases s <;> simp [wrap,he]
      · have : s = false := by cases s <;> first | rfl | exact False.elim (Nat.not_succ_le_self n (ht rfl))
        subst s
        rw [show (n+1)%2 = 1 by omega]
        simp [wrap]

theorem turn (hn : 2 ≤ n) (he : n % 2 = 0)
    (s : Bool) (f : Fin n → Bool) {x y : Bool}
    (hx : x = f (wrap hn (shift s 0))) (hy : y = f (wrap hn (shift s 1)))
    (h : ∀ i : Fin n, 2 ≤ i.val → f i = f (wrap hn (shift s i.val))) :
    Transfers s x y (f (wrap hn 0)) (f (wrap hn 1)) ∧
      ∀ i, f i = f (wrap hn 0) ∨ f i = f (wrap hn 1) := by
  have hh := thread_color hn he s f h
  constructor
  · cases s
    · exact ⟨hx.trans (hh 2 (by decide) (by omega) (by simp)),
        hy.trans (hh 3 (by decide) (by omega) (by simp))⟩
    · exact ⟨hx,hy.trans (hh 2 (by decide) (by omega) (by omega))⟩
  intro i
  have hi : f i = f (wrap hn i.val) := by rw [wrap_small hn i.isLt]
  rw [hi]
  by_cases hu : 2 ≤ i.val
  · rw [hh _ hu (by omega) (by omega)]
    have hi' : i.val%2 = 0 ∨ i.val%2 = 1 := by omega
    rcases hi' with he' | he' <;> cases s <;> simp [he']
  · rcases (by omega : i.val = 0 ∨ i.val = 1) with e | e <;> simp [e]

end LinearArboricity.Cut.Router
