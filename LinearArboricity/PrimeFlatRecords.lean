import LinearArboricity.PaymentEndLabels

/-! Advancing the four individual tests during levels with no
transfers, using the original tag type. -/

open Finset SimpleGraph Real
open scoped Classical

namespace LinearArboricity.Channel
open Payment Fragments Scale

universe u

variable {V J I U : Type u} [Fintype V] [Fintype J] [Fintype I] [Fintype U]
    {l : Labels U J I V} {H : I → SimpleGraph V} {k d c r n : ℕ}
    {D : J → Task V k} {q t : ℝ} {M : J → V → ℕ}

namespace Turn

variable {W : Type u} [Fintype W] {name : U → W} {bit : U → Bool}
    {x : W → Bool} {X : Finset V} {a : ℝ}

omit [Fintype I] in
theorem flat_safe (h : Subjects D d q t) (l : Labels U J I V) (c : ℕ) (X : Finset V)
    (j : J) (i : I) :
    ∑ v ∈ X \ X, density (number l) c j i v ≤
      2/Real.log d^3 * (2*Body.weight d (D j).J) := by
  have hh := zero_lt_one.trans h.large.growth.log_degree
  have hn : 0 ≤ Body.weight d (D j).J :=
    sum_nonneg fun _ _ => Body.share_nonneg h.large.regular _ _
  rw [show X \ X = ∅ by simp,sum_empty]
  positivity

theorem static_records (p : Book D M d q t (number l) (2*c:ℕ) r)
    (z : Waste D (number l) (2*c:ℕ) d X (Channel.toll d a r))
    (h : Subjects D d q t) (s : Source D M d)
    (hl : Law l.tags name (2*c:ℕ) k (fun _ => 12) (8*(d:ℝ)^3))
    (ht : LevelTests D d q t (2*c:ℕ) X l.tags name bit x)
    (hb : Room (l.branch (readBit name bit x)).tags D c) :
    Book D M d q t (number (l.branch (readBit name bit x))) c (r+1) ∧
    Waste D (number (l.branch (readBit name bit x))) c d X (Channel.toll d a (r+1)) := by
  have hw : Counts l.tags name bit x (number l) (number (l.branch (readBit name bit x))) := by
    refine ⟨fun _ _ _ => pile_size _ _ _ _,?_⟩
    intro j i v b
    rw [number,branch_pile,Fragments.child,Labels.tags]
    congr 1
    ext e
    simp [readBit,and_assoc]
  have hc (j : J) : (fun _ : J => (12:ℝ)) j ≤ 2*L2 d^600 := by
    have hh := h.large.regular.scale.trans
      (le_self_pow₀ h.large.regular.one (by decide : 600 ≠ 0))
    dsimp
    linarith
  have ho : (↑(2*c:ℕ):ℝ)/2 = c := by push_cast; ring
  have he : Enough (number (l.branch (readBit name bit x))) ((↑(2*c:ℕ):ℝ)/2) := by
    rw [ho]
    intro j i v
    rw [number,pile_size]
    exact (single_le_sum (f := fun a => (((l.branch (readBit name bit x)).tags a i v).card : ℝ))
      (fun _ _ => by positivity) (mem_univ j)).trans (hb.fits i v)
  have hy : Channel.toll d a r + 2/Real.log d^3 + 4*(2/Real.log d^3) = Channel.toll d a (r+1) := by
    unfold Channel.toll
    rw [Nat.cast_succ]
    ring
  have h₁ := p.step h s.panels he hw hl hc ht
  have h₂ := z.next p s h hw ht (Subset.refl _) (flat_safe h l (2*c) X)
  rw [ho] at h₁
  rw [hy,ho] at h₂
  exact ⟨h₁,h₂⟩

end Turn
end LinearArboricity.Channel
