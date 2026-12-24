import LinearArboricity.PaymentEndCounts

/-! Advancing the last level and reading its output as the
scalar and pair tests for the actual colors. -/

open Finset SimpleGraph Real
open scoped Classical

namespace LinearArboricity.Payment.Endgame

open Scale Body Waiting Splitting Fragments Terminal Terminal.Project
  Terminal.Links Terminal.Trace Terminal.Directions Terminal.Sequence Terminal.Free.Slots

universe u

variable {V : Type u} [Fintype V] {b : Setup V} {i : b.Time} {s : Position b i.val}
    {A : Finset (Finset V)} {D : b.Tasks i} {k r n m : ℕ}
    {W I U : Type u} [Fintype W] [Fintype I] [Fintype U]

namespace Supply

variable (p : Supply b i s A D n W I U) {z : I → Bool} {Y : Finset V}
    {order : W × Bool ≃ b.Ink i}

lemma tested (order : W × Bool ≃ b.Ink i) (h : p.FinalBook z)
    (ht : ∀ j c v, (p.task order z j).tag c v ≤ 2)
    (hw : Waste D (p.after z) 1 b.d Y (iota b.w))
    (hc : ∀ j, (p.task order z j).Charges b.d (Payment.sep b.w i.val) b.C)
    (j : b.BodyID) :
    (p.task order z j).Tested b.d (b.quota i) (b.time i) (Payment.sep b.w i.val)
      b.C (iota b.w) Y := by
  refine ⟨hc j,ht j,?_,?_,?_⟩
  · intro c
    obtain ⟨w,rfl⟩ := order.surjective c
    have hh := hw j w
    simp only [density,mul_one] at hh
    rw [← Body.sum_div] at hh
    simp only [p.count]
    change ∑ v ∈ Y, (p.after z j w v:ℝ) ≤ 2*iota b.w*weight b.d (D j).J
    linarith only [hh]
  · intro c X y hx g hg
    obtain ⟨w,rfl⟩ := order.surjective c
    refine ⟨_,p.steps,?_⟩
    rw [p.origin]
    simp only [p.count]
    have he : density (p.after z) 1 j w = fun v => (p.after z j w v:ℝ)/2 := by
      ext v
      simp only [density,mul_one]
    simpa only [he] using h.scalar j w X y hx g hg
  · obtain ⟨a,E,L,ha,he,hl,hh⟩ := (h.pairs j).entries
    refine ⟨_,a,E,L,p.steps,ha.trans ?_,he,hl,?_⟩
    · have hp := Fintype.card_congr order
      rw [Fintype.card_fin] at hp
      rw [hp]
      linarith
    · intro u v huv
      rw [p.pair,p.origin_pair]
      exact hh u v huv

include p in
lemma subjects : Subjects D b.d (b.quota i) (b.time i) :=
  s.subjects p.course.matches_task

lemma cap_bound (b : Setup V) (large : b.BodyID → Prop) (j : b.BodyID) :
    lastCap b.d large j ≤ 2*L2 b.d^600 := by
  have hh := b.large.regular.scale.trans
    (le_self_pow₀ b.large.regular.one (by decide : 600 ≠ 0))
  unfold lastCap
  split <;> linarith only [hh]

variable {N : Type u} [Fintype N] {name : I → N} {bit : I → Bool} {x : N → Bool}

omit [Fintype N] in
lemma counted (he : ∀ e, z e = (x (name e) == bit e)) :
    Counts p.tags name bit x (multiplicity p.tags) (p.after z) := by
  refine ⟨fun _ _ _ => rfl,?_⟩
  intro j w v a
  simp only [after,child,readBit,he]

lemma last (order : W × Bool ≃ b.Ink i)
    (ht : ∀ j c v, (p.task order z j).tag c v ≤ 2)
    {K : ℕ} (hl : Law p.tags name 2 (b.ks.get i) (lastCap b.d (isLarge D b.d)) ((b.d:ℝ)^K))
    (ha : LevelTests D b.d (b.quota i) (b.time i) 2 p.X p.tags name bit x)
    (he : ∀ e, z e = (x (name e) == bit e))
    (hx : p.X ⊆ Y)
    (hw : ∀ j w, ∑ v ∈ Y \ p.X, density (multiplicity p.tags) 2 j w v ≤
      4/log b.d^3 * (2*weight b.d (D j).J)) :
    p.FinalBook z ∧ Waste D (p.after z) 1 b.d Y (iota b.w) := by
  have hp := p.counted he
  have hb := p.book.step p.subjects p.course.source.panels (p.enough order ht)
    hp hl (cap_bound b _) ha
  have hu := p.waste.next p.book p.course.source p.subjects hp ha hx hw
  norm_num only [show (2:ℝ)/2 = 1 by norm_num] at hb hu
  refine ⟨hb,fun j w => (hu j w).trans (mul_le_mul_of_nonneg_right ?_ ?_)⟩
  · exact le_trans (le_of_eq (by ring)) p.margin
  · exact sum_nonneg fun v _ => share_nonneg b.large.regular _ _

end Supply
end LinearArboricity.Payment.Endgame
