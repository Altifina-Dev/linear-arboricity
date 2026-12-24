import LinearArboricity.FullWirePayments
import LinearArboricity.FullProtectFloor

/-! Side measures for the individual colors in §10.1. The scalar
bounds ensure that the actual mass of either side already exceeds
the minimum allowance for interval tests. -/

open Finset SimpleGraph Real
open scoped Classical

namespace LinearArboricity.Payment
open Body Scale Waiting

universe u

variable {V : Type u} [Fintype V] {I : Type*} [Fintype I] {d k : ℕ}
    {q t ε K ι : ℝ} {T : I → Task V k} {X : Finset V}

noncomputable def colorSide (T : I → Task V k) (s : Bool) (a : I × Fin k) :=
  Waiting.tags 1 ((T a.1).tag a.2) (if s then (T a.1).A else (T a.1).B)

noncomputable def colorSides (T : I → Task V k) :=
  Sum.elim (colorSide T true) (colorSide T false)

lemma Task.Data.side_floor {F : Task V k} (h : F.Data d q t ε K ι X) (hd : Pool.Large d)
    (j : Fin k) (Y : Finset V) (hy : Y = F.A ∨ Y = F.B) :
    log d ^ 12 ≤ ∑ v, Waiting.tags 1 (F.tag j) Y v := by
  have hs := h.scalar j _ _ (.inl ⟨hy,rfl⟩) _ (.inl rfl)
  simp only [one_mul, Task.center, sum_sub_distrib] at hs
  have hw : L4 d ^ (-(3:ℝ)/4) * (verts F.J).card ≤ Body.weight d F.J * (1 / 100) := by
    refine (mul_le_mul_of_nonneg_left (h.toShape.weight_lower hd)
      (Real.rpow_nonneg hd.pos.le _)).trans ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (small_scalar hd) (h.toShape.weight_pos hd).le
  have he : 2 * ∑ v ∈ Y, share d F.J v = Body.weight d F.J := by
    rcases hy with rfl | rfl
    · exact h.toShape.weight_half
    have hh := weight_verts d F.J
    rw [← h.union,sum_union h.disjoint] at hh
    linarith only [hh,h.toShape.weight_half]
  rw [Waiting.tags_sum,univ_inter,Nat.cast_one,mul_one,Body.sum_div]
  linarith only [(abs_le.mp hs).1,hw,he,h.toShape.weight_pos hd,weight_eighth hd h.expander]

lemma Inputs.protect_side (h : Inputs T d q t ε K ι X) (ht : Supported T d) (s : Bool) :
    Protect.Measures (colorSide T s) (fun a => ∑ v, colorSide T s a v) 1 d := by
  have hm := h.protection ht
  have he (a : I × Fin k) (v : V) :
      colorSide T s a v = colorMeasure T a v ∨ colorSide T s a v = 0 := by
    simp only [colorSide,colorMeasure,Waiting.tags,mem_univ,if_true]
    split <;> split <;> first | exact Or.inl rfl | exact Or.inr rfl
  refine ⟨?_,fun _ => le_rfl,?_,?_⟩
  · intro a v
    rcases he a v with hh|hh
    · rw [hh]
      exact hm.range a v
    · rw [hh]
      norm_num
  · intro a
    apply (h.data a.1).side_floor h.large a.2
    split <;> first | exact Or.inl rfl | exact Or.inr rfl
  · intro v
    refine le_trans (card_le_card ?_) (hm.overlap v)
    intro a ha
    have hp := (mem_filter.mp ha).2
    rw [(he a v).resolve_right (ne_of_gt hp)] at hp
    exact mem_filter.mpr ⟨mem_univ _,hp⟩

lemma Inputs.protect_sides (h : Inputs T d q t ε K ι X) (ht : Supported T d) (hd : 2 ≤ d) :
    Protect.Measures (colorSides T) (fun a => ∑ v, colorSides T a v) 2 d := by
  have hh := (h.protect_side ht true).combine (h.protect_side ht false) hd
  refine ⟨hh.range,fun _ => le_rfl,?_,hh.overlap⟩
  rintro (a|a)
  · exact (h.protect_side ht true).large a
  · exact (h.protect_side ht false).large a

end LinearArboricity.Payment
