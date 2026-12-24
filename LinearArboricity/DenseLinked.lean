import LinearArboricity.DenseDepart

/-! A realized connection is a list of ordinary switches followed by
two simultaneous switches that lead to the same physical vertex.
The inductive description retains every individual freshness check. -/

open scoped Classical
open Finset

namespace LinearArboricity.Dense.Template

variable {n : ℕ} {u v : Cursor n} {s s' : Pivot n} {l : Layer} {d : Bool}
    {ω : Placement n} {M M' : WalkMarks n} {Q : Finset (Cell n)} {t b k : ℕ}
    {r : Line n → ℕ} {z z' : Label n} {i j : Ink n}

inductive Linked [NeZero n] (ω : Placement n) (t : ℕ) :
    WalkMarks n → Cursor n → Ink n → Cursor n → WalkMarks n → Prop
  | finish {M : WalkMarks n} {u v : Cursor n} {s s' : Pivot n} {d d' l z z'} :
      Departs u s d l → Departs v s' d' l → u.ink.1 ≠ v.ink.1 →
      Meeting M.all t ω l s s' z z' →
      Linked ω t M u v.ink v (M.close s s' z z')
  | more {M N : WalkMarks n} {u v : Cursor n} {s : Pivot n} {j : Ink n} {d l z} :
      Departs u s d l → u.ink.1 ≠ j.1 → Continuing M.all t ω s {(l, j)} z →
      Linked ω t (M.advance ω s z {(l, j)}) (resume ω s z (l, j)) u.ink v N →
      Linked ω t M u j v N

def walkCost (r : Line n → ℕ) (i j : Ink n) (k : ℕ) (l : Line n) :=
  r l + if i.2 = l.2 ∨ j.2 = l.2 then k else 0

lemma cost_le (r : Line n → ℕ) (i j : Ink n) (k : ℕ) (l : Line n) :
    r l ≤ walkCost r i j k l := Nat.le_add_right _ _

lemma cost_next (r : Line n → ℕ) (i j : Ink n) (k : ℕ) :
    walkCost (walkCost r i j 1) j i k = walkCost r i j (k + 1) := by
  funext l
  unfold walkCost
  have he : (j.2 = l.2 ∨ i.2 = l.2) ↔ (i.2 = l.2 ∨ j.2 = l.2) := or_comm
  simp only [he]
  split <;> omega

lemma WalkMarks.Bounds.mono (h : WalkMarks.Bounds Q t b r M) {b' : ℕ} {r' : Line n → ℕ}
    (hb : b ≤ b') (hr : ∀ l, r l ≤ r' l) : WalkMarks.Bounds Q t b' r' M := by
  refine ⟨h.init, h.kept, h.origin, h.total.trans (Nat.add_le_add_left
    (Nat.mul_le_mul_left _ hb) _), fun l => ?_, fun l => ?_⟩
  · have hh := hr l
    have := h.cap_next l
    omega
  · have hh := hr l
    have := h.cap l
    omega

def Preserved (M N : WalkMarks n) (u v : Cursor n) :=
  ∀ x, Pending M x → u.id ≠ x.id → v.id ≠ x.id → Pending N x

lemma Preserved.close (h : Departs u s d l) {d'} (h' : Departs v s' d' l) :
    Preserved M (M.close s s' z z') u v := by
  intro x hx hu hv
  apply hx.close
  · rwa [h.1]
  · rwa [h'.1]

variable [NeZero n]

lemma Preserved.advance (hm : WalkMarks.Bounds Q t b r M) (h : Departs u s d l)
    (hz : Continuing M.all t ω s {(l, j)} z)
    (hr : Preserved (M.advance ω s z {(l, j)}) M' (resume ω s z (l, j)) v) :
    Preserved M M' u v := by
  intro x hx hu hv
  refine hr x (hx.advance ?_ ω z _) (hx.fresh hm (hz.ahead_mem (mem_singleton_self _))) hv
  rwa [h.1]

end LinearArboricity.Dense.Template
