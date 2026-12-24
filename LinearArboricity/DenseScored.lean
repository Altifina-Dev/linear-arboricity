import LinearArboricity.DensePairPatch

/-! Interchanges along one walk. Its total effect consists of the
two unpaid changes at the vertices reached after the first switches. -/

open scoped Classical
open Finset

namespace LinearArboricity.Dense.Template

universe u

variable {V : Type u} {U : Finset V} {q n : ℕ} [NeZero n] {H : SimpleGraph V}
    {f : Frame U q n} {ω : Placement n} {j k : Ink n} {u v : Cursor n}
    {Q : Finset (Cell n)} {B : Board q n} {M N : WalkMarks n} {t : ℕ}

def Correspond (a b c d : Ink n) := (a = c ∧ b = d) ∨ (a = d ∧ b = c)

omit [NeZero n] in
lemma Correspond.turn {i j k l : Ink n} (h : Correspond i j k l) : Correspond j i k l :=
  (Or.symm h).imp And.symm And.symm

theorem Linked.render (h : Linked ω t M u j v N)
    (ha : Available H f ω Q) (hc : Correspond u.ink j v.ink k)
    (hb : B.Valid H f ω Q M.all) (hu : B.Ready Q M.all u.id) (hv : B.Ready Q M.all v.id)
    (hne : u.id ≠ v.id) :
    ∃ B' : Board q n, B'.Valid H f ω Q N.all ∧ B.patch.domain ⊆ B'.patch.domain ∧
      (∀ w : Cursor n, B.Ready Q M.all w.id → u.id ≠ w.id → v.id ≠ w.id → B'.Ready Q N.all w.id) ∧
      ∀ p : V → Fin q → ℤ, B'.patch.effect f ω p =
        B.patch.effect f ω p + (debt f ω p u j + debt f ω p v k) := by
  induction h generalizing B with
  | @finish M u v s s' d d' l z z' hs hs' hi hz =>
    have he := (Or.resolve_left hc fun hh => hi (congrArg Prod.fst hh.1)).1
    subst k
    exact hu.close hv hb ha hs hs' hi hz
  | @more M N u v s j d l z hs hi hz _ ih =>
    obtain ⟨B₁, hb₁, hsub₁, hu₁, hh, he⟩ := hu.advance hb ha hs hi hz
    obtain ⟨hv₁, hn⟩ := hh v hv hne
    obtain ⟨B₂, hb₂, hsub₂, hh₂, he₂⟩ := ih hc.turn hb₁ hu₁ hv₁ hn
    refine ⟨B₂, hb₂, hsub₁.trans hsub₂, ?_, ?_⟩
    · intro w hw h₁ h₂
      obtain ⟨hw', hn'⟩ := hh w hw h₁
      exact hh₂ w hw' hn' h₂
    · intro p
      rw [he₂, he]
      ring

end LinearArboricity.Dense.Template
