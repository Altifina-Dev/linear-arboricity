import LinearArboricity.DenseScored

/-! Applying all the walks accounts for the two end changes of every
pair exactly once, and preserves every earlier switch. -/

open scoped Classical
open Finset

namespace LinearArboricity.Dense.Template

universe u

variable {V : Type u} {U : Finset V} {q n : ℕ} [NeZero n] {H : SimpleGraph V}
    {f : Frame U q n} {ω : Placement n} {E : Type*} {A : Finset E}
    {p : E → E} {u : E → Cursor n} {j : E → Ink n}
    {Q : Finset (Cell n)} {B : Board q n} {M N : WalkMarks n} {t : ℕ}

lemma withoutPair_sum {a : E} (hp : PairsOn A p) (ha : a ∈ A) (w : E → ℤ) :
    ∑ x ∈ A, w x = w a + w (p a) + ∑ x ∈ withoutPair A p a, w x := by
  obtain ⟨hb, hn, _⟩ := hp a ha
  have hh := add_sum_erase (A.erase a) w (mem_erase.mpr ⟨hn, hb⟩)
  rw [add_assoc, withoutPair, hh, add_sum_erase _ _ ha]

theorem LinkedAll.render (h : LinkedAll ω t p u j A M N)
    (ha : Available H f ω Q)
    (hc : ∀ a ∈ A, Correspond (u a).ink (j a) (u (p a)).ink (j (p a)))
    (hb : B.Valid H f ω Q M.all) (hu : ∀ a ∈ A, B.Ready Q M.all (u a).id) :
    ∃ B' : Board q n, B'.Valid H f ω Q N.all ∧ B.patch.domain ⊆ B'.patch.domain ∧
      ∀ w : V → Fin q → ℤ, B'.patch.effect f ω w =
        B.patch.effect f ω w + ∑ a ∈ A, debt f ω w (u a) (j a) := by
  induction h generalizing B with
  | done => exact ⟨B, hb, Subset.refl _, by simp⟩
  | @next A M N O a ha' hp hu' hl _ ih =>
    have hpa := (hp a ha').1
    obtain ⟨B₁, hb₁, hs₁, hh, he⟩ := hl.render ha (hc a ha') hb
      (hu _ ha') (hu _ hpa) (hu'.different _ ha' _ hpa (hp a ha').2.1.symm)
    have hready (b) (h : b ∈ withoutPair A p a) : B₁.Ready Q N.all (u b).id := by
      obtain ⟨hn, hn', hb⟩ := mem_withoutPair.mp h
      exact hh _ (hu _ hb) (hu'.different _ ha' _ hb hn'.symm)
        (hu'.different _ hpa _ hb hn.symm)
    obtain ⟨B₂, hb₂, hs₂, he'⟩ := ih (fun _ hx => hc _ (withoutPair_subset _ _ _ hx)) hb₁ hready
    refine ⟨B₂, hb₂, hs₁.trans hs₂, ?_⟩
    intro w
    rw [he', he, withoutPair_sum hp ha']
    ring

end LinearArboricity.Dense.Template
