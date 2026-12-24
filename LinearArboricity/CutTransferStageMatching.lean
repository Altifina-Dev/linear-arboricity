import LinearArboricity.CutTransferMarkChecks
import LinearArboricity.CutTransferInitial

/-!
Applying the rank matching to all actual labels, including the side
tests and coincidence tests. Additional local tests share the same marks.
-/

open Finset SimpleGraph Real
open scoped Classical

namespace LinearArboricity.Cycles.StageRanks

open Cut Cut.Draw Body LinearArboricity.Scale Payment Nibble Ranks

attribute [local instance 2500] pointDec rankDec

universe u

variable {k : ℕ} {V : Type u} [Fintype V] {I Y : Type u} [Fintype I] [Fintype Y]
    {M : SimpleGraph V} {R : I → Fin k → Y → Finset V}
    {T : I → Payment.Task Y k} {i : I} {u v : Y} {c : Fin k} {x : V}
    {d n : ℕ} {q t : ℝ} {a : Fin n → I} {l r : Fin n → Y}

structure StageMatching (T : I → Payment.Task Y k) (M : SimpleGraph V)
    (R : I → Fin k → Y → Finset V) (d : ℕ) (q t : ℝ)
    (a : Fin n → I) (l r : Fin n → Y) (f : V → Bool) (P : Finset (Link V n)) : Prop
    extends Lists (eligible T M R d) a l r, MarkedInputs T R d t f,
      Output M (retain (candidate M R a l r) f) (activeControls (controls T R a l r) f)
        (sizes T q) (height d) P

theorem stage_matching :
    ∃ H : ℝ, ∀ (d k : ℕ) (q t : ℝ), Growth 60000000 d → H ≤ height d → StageSize d k q →
      ∀ (I V Y : Type u) [Fintype I] [Fintype V] [Fintype Y] (T : I → Payment.Task Y k)
        (M : SimpleGraph V) (R : I → Fin k → Y → Finset V) (Z : Type u) [Fintype Z]
        (tasks : Z → Cut.Draw.Task V), Post T M R d q t →
        (∀ i v, ((T i).Q.degree v : ℝ) ≤ 4*q) →
        (∀ i, PoolStart (T i).J (T i).Q (T i).A (T i).B d t) →
        Checked tasks (tau d) (width d) (width d*togetherCost d/2) →
          ∃ (n : ℕ) (a : Fin n → I) (l r : Fin n → Y) (f : V → Bool) (P : Finset (Link V n)),
            StageMatching T M R d q t a l r f P ∧ ∀ z, (tasks z).good f := by
  obtain ⟨H,run⟩ := simultaneous.{u}
  refine ⟨H,?_⟩
  intro d k q t g hh s I V Y fI fV fY T M R Z fZ tasks b ht w e
  obtain ⟨n,a,l,r,h⟩ := labels (eligible T M R d)
  have hc := (b.checked s g w).join e
  have he : 0 ≤ togetherCost d := by unfold togetherCost; positivity
  have hn := mul_le_mul_of_nonneg_right s.scope_bound.2 he
  have ht' := hc.weaken le_rfl (by linarith only [hn] :
    (n0 d:ℝ)^3 * togetherCost d + width d*togetherCost d/2 ≤ width d*togetherCost d)
  have hk := s.positive
  have hp := s.large.tau
  have hf := s.fee_bound.trans_lt s.test_small
  have hu : meanDegree d k ≤ exp (height d) :=
    s.cap.trans (le_trans (by linarith only [hk]) s.k_large)
  obtain ⟨f,P,hf,hP⟩ := run (height d) (meanDegree d k) (tau d) (20*k)
    (width d) (width d*togetherCost d) hh s.lower hu hp.1 hp.2 (by positivity)
    (by linarith only [hk,s.test_width]) hf (by unfold width; positivity) s.group_risk
    V n M _ _ (Index T) _ _ _ _ (b.initial s h ht) (b.degree_cap s h) ht'
  exact ⟨n,a,l,r,f,P,⟨h,b.read (fun z ↦ hf (.inl z)),hP⟩,fun z ↦ hf (.inr z)⟩

end LinearArboricity.Cycles.StageRanks
