import LinearArboricity.DenseLinked

/-! Extend one pair of walks along its prescribed layer sequence. The
last two switches lead to the same vertex. The construction preserves
the pending strands of all other pairs. -/

open scoped Classical
open Finset

namespace LinearArboricity.Dense.Template

universe u

variable {V : Type u} [Fintype V] {U : Finset V} {q m n : ℕ} [NeZero n] {H : SimpleGraph V}
  {F : Fin q → SimpleGraph V} {T I : Fin q → Finset V} {μ : ℝ}
  {f : Frame U q n} {ω : Placement n} {Q : Finset (Cell n)}
  {u v : Cursor n} {j : Ink n} {M : WalkMarks n}
  {t d K b k : ℕ} {r : Line n → ℕ}

theorem Connection.realize (h : Connection u.ink j v.ink u.layer v.layer k)
    (hi : u.ink.1 ≠ j.1) (hs : Balanced H f T I F m μ ω) (hw : m = 2 * n)
    (hb : WalkBudget Q m t d K) (hm : WalkMarks.Bounds Q t b r M)
    (hk : b + k ≤ K) (hc : ∀ l, walkCost r u.ink j k l ≤ d)
    (hu : Pending M u) (hv : Pending M v) (hne : u.id ≠ v.id) :
    ∃ N, Linked ω t M u j v N ∧ Preserved M N u v ∧
      WalkMarks.Bounds Q t (b + k) (walkCost r u.ink j k) N := by
  induction k generalizing u j M b r with
  | zero => cases h
  | succ k ih =>
    have cap := hb.capacity hm (show b ≤ K by omega)
      (fun l => (cost_le _ _ _ _ _).trans (hc l))
    cases h with
    | @finish _ _ _ l _ h₁ h₂ =>
      obtain ⟨s, a, ha⟩ := departure u h₁
      obtain ⟨s', a', ha'⟩ := departure v h₂
      have hh : s.1 ≠ s'.1 := by
        change s.ink.1 ≠ s'.ink.1
        rwa [ha.ink, ha'.ink]
      obtain ⟨z, z', hz⟩ := cap.close hs hb.margin l hh
      have hm' := hm.close hz (hu.known ha) (hv.known ha') (hu.unused ha) (hv.unused ha')
      exact ⟨_, .finish ha ha' hi hz, .close ha ha', hm'.mono (by omega) (cost_le _ _ _ _)⟩
    | @more _ _ _ _ l _ _ h₁ h₂ =>
      obtain ⟨s, a, ha⟩ := departure u h₁
      let e : Exit n := (l, j)
      have hh : 11 * (WalkMarks.load t d + 2 * t) < n := by
        have := hb.margin
        omega
      have he : ({e} : Finset (Exit n)).card ≤ 2 := by simp
      obtain ⟨z, hz⟩ := cap.advance hh ω s he
      let u' := resume ω s z e
      have hm' := hm.advance hz he (hu.known ha) (hu.unused ha) (cost_le r u.ink j 1)
        (by intro e' he'; rw [mem_singleton.mp he']; simp [walkCost, e])
      have hu' := hz.pending hm (hu.known ha)
      have hv' := hv.advance (s := s) (by rwa [ha.1]) ω z {e}
      have hne' := hv.fresh hm (u := u') (hz.ahead_mem (mem_singleton_self e))
      have hc' : ∀ l, walkCost (walkCost r u.ink j 1) j u.ink k l ≤ d := by
        rw [cost_next]
        exact hc
      obtain ⟨N, hl, hp, hn⟩ := ih (u := u') h₂ hi.symm hm' (by omega) hc' hu' hv' hne'
      change WalkMarks.Bounds _ _ _ (walkCost (walkCost r u.ink j 1) j u.ink k) _ at hn
      rw [cost_next, show b + 1 + k = b + (k + 1) by omega] at hn
      exact ⟨N, .more ha hi hz hl, .advance hm ha hz hp, hn⟩

end LinearArboricity.Dense.Template
