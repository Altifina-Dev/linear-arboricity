import LinearArboricity.TurnFee
import LinearArboricity.TurnTilt

/-! The two budgets of a prescribed split. Mark costs are summed
over all groups. Defects charge at most one unit per affected group. -/

open Finset SimpleGraph
open scoped Classical

namespace LinearArboricity.Channel.Turn
open Signs Fragments Separation Splitting

universe u

variable {V J I U : Type u} [Fintype V] [Fintype J] [Fintype I] [Fintype U]
    {l : Labels U J I V} {H : I → SimpleGraph V} {R : I → V → Finset V}
    {o : I → V → V → Bool} {k : ℕ}

open Payment

variable {W : Type u} [Fintype W] {P : Point I V J → Prop}
    {name : Dart I V U J k → W} {bit : Dart I V U J k → Bool} {d : ℕ}

omit [Fintype J] in
theorem fee_cap (l : Labels U J I V) (k : ℕ)
    (j : J) {w : ℝ} (hd : 8 ≤ (d : ℝ)) (hw : 0 ≤ w)
    (hk : 1 ≤ (k:ℝ)) (hc : Fintype.card I * (k:ℝ) ≤ d)
    (ht : ∀ i, ∑ v, ((pile l j i v).card : ℝ) ≤ 4*k*w) :
    (⌈(((groupTags l k j).card:ℝ)+(portsAt V I j).card)/(d:ℝ)^3⌉₊:ℝ) ≤
      2*max 1 (w / d) := by
  apply two_fees hd
  rw [← Nat.cast_add]
  apply le_trans (Nat.cast_le.mpr (fee_size l k j))
  rw [Nat.cast_add,tag_count,Nat.cast_mul,Nat.cast_ofNat]
  have hh := sum_le_sum (s := univ) (fun i _ => ht i)
  rw [sum_const,card_univ,nsmul_eq_mul] at hh
  have hu := (le_mul_of_one_le_right (Nat.cast_nonneg _) hk).trans hc
  linarith only [hh,mul_le_mul_of_nonneg_right hc hw,hu,Nat.cast_nonneg (α := ℝ) d]

theorem single_bill (a b f : ℤ) (p : Prop) (hf : 0 ≤ f)
    (he : |a-b| ≤ f + (if p then 2 else 0) + 1) :
    HubSplit ((|a+b|:ℤ):ℝ) ((|a|:ℤ):ℝ) ((|b|:ℤ):ℝ) (f:ℝ) (if p then 1 else 0) := by
  let c := f + if p then 1 else (0:ℤ)
  have hc : 0 ≤ c := by unfold c; split <;> omega
  have hh : |a-b| ≤ 2*c+1 := by
    unfold c
    split <;> rename_i h
    · rw [if_pos h] at he
      omega
    · rw [if_neg h] at he
      omega
  refine HubSplit.of_signs (fun _ : Unit => a) (fun _ => b) (fun _ => c)
    (by simp) (by simp) (by simp) (fun _ => hc) ?_ (fun _ => hh)
  by_cases hp : p <;> simp [c,hp]

end LinearArboricity.Channel.Turn
