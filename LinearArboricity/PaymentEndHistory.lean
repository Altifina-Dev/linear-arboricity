import LinearArboricity.PaymentEndLabels
import LinearArboricity.TurnExpenses

/-! Side differences of the actual tags and the three rounds of
possible defects in the trace for the final split. -/

open Finset SimpleGraph Real
open scoped Classical

namespace LinearArboricity.Channel.Turn

open Body Payment Terminal.Project

universe u

variable {V J I U : Type u} [Fintype V] [Fintype I] [Fintype U]
    {l : Labels U J I V} {k d r : ℕ} {D : J → Task V k} {a C : ℝ}

theorem Expenses.history (h : Expenses D (skew l) d r 3 a)
    (hl : ∀ z, l.side (l.col z) (l.vtx z) = true ↔ l.vtx z ∈ (D (l.col z)).A)
    (hr : ∀ z, l.side (l.col z) (l.vtx z) = false ↔ l.vtx z ∈ (D (l.col z)).B)
    (hd : 1 ≤ (d:ℝ)) (ha : 0 < a) (hc : 100000 ≤ C) (hdep : (r:ℝ) ≤ 10*log d) :
    Terminal.Project.History D l.tags l.flag d a C := by
  refine ⟨by linarith only [hc],?_,?_,?_⟩
  · intro j i v e he
    obtain ⟨rfl,rfl,rfl⟩ := l.mem_tags.mp he
    exact hl e
  · intro j i v e he
    obtain ⟨rfl,rfl,rfl⟩ := l.mem_tags.mp he
    exact hr e
  intro j
  obtain ⟨z,t,hz,hm,ht⟩ := h j
  have hw : 0 ≤ weight d (D j).J :=
    sum_nonneg fun _ _ => div_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr hd)
  have hg := mul_le_mul_of_nonneg_right hc (Real.log_nonneg hd)
  have hh : 0 ≤ baseMass d (D j).J := zero_le_one.trans (le_max_left _ _)
  have hs : (4:ℝ)*r ≤ C*log d := by linarith only [hdep,hg,Real.log_nonneg hd]
  refine ⟨skew l j,r,z,t,hz,?_,by linarith only [hs,Nat.cast_nonneg (α := ℝ) r],?_,?_,?_⟩
  · intro i
    rw [l.diff,abs_of_nonneg (skew_pos _ _ _),skew,Int.cast_abs]
  · linarith only [hm,mul_le_mul_of_nonneg_right hs hh]
  · intro _
    have hb := zero_lt_one.trans_le hd
    refine ht.trans ((mul_le_mul_of_nonneg_left (min_le_right _ _) (Nat.cast_nonneg _)).trans ?_)
    let w := weight d (D j).J
    have hu : 0 ≤ k*w/(d*a) := by unfold w; positivity
    have he : 400*k*w/(d*a) = 400*(k*w/(d*a)) := by ring
    change ((3:ℕ):ℝ)*(400*k*w/(d*a)+1) ≤ C*(k*w/(d*a)+1)
    rw [he]
    push_cast
    linarith only [hu,hc,mul_le_mul_of_nonneg_right hc hu]
  · intro _
    refine ht.trans ((mul_le_mul_of_nonneg_left (min_le_left _ _) (Nat.cast_nonneg _)).trans ?_)
    exact mul_le_mul_of_nonneg_right (by push_cast; linarith only [hc]) (Nat.cast_nonneg _)

end LinearArboricity.Channel.Turn
