import LinearArboricity.RoundingStage

/-! Rounding two nested families of bins with no integrality
hypothesis. One arc per outer bin accounts for all its free positions. -/

open Finset
open scoped Classical

namespace LinearArboricity.Balance

universe u v w
variable {E : Type u} {V : Type v} {W : Type w} [Fintype E] [Fintype V] [Fintype W]
    {s t : E → V} {u : V → W} {f : E → ℝ}

omit [Fintype V] in
theorem net_zero (s t : E → W) (f : E → ℝ) : ∑ v, net s t f v = 0 := by
  unfold net
  rw [sum_comm]
  simp [sum_sub_distrib]

def outer (u : V → W) : V ⊕ W → Option W :=
  Sum.elim (some ∘ u) some

def extra (t : E → V) (W : Type*) : E ⊕ W → (V ⊕ W) ⊕ Unit :=
  Sum.elim (Sum.inl ∘ Sum.inl ∘ t) (fun _ => .inr ())

def collapse (u : V → W) : (V ⊕ W) ⊕ Unit → Option W :=
  Sum.elim (outer u) (fun _ => none)

def beginAt (s : E → V) (W : Type*) : E ⊕ W → (V ⊕ W) ⊕ Unit :=
  Sum.inl ∘ Sum.map s id

omit [Fintype V] in
theorem net_point (s t : E → V) (u : V → W) (g : E ⊕ W → ℝ) (x : W) :
    net (collapse u ∘ beginAt s W) (collapse u ∘ extra t W) g (some x) =
      net (u ∘ s) (u ∘ t) (fun e => g (.inl e)) x + g (.inr x) := by
  simp [net,Fintype.sum_sum_type,collapse,outer,beginAt,extra]
  ring

omit [Fintype V] in
theorem net_inside (s t : E → V) (g : E ⊕ W → ℝ) (x : V) :
    net (beginAt s W) (extra t W) g (.inl (.inl x)) =
      net s t (fun e => g (.inl e)) x := by
  simp [net,Fintype.sum_sum_type,beginAt,extra]

omit [Fintype V] in
theorem net_outside (s t : E → V) (g : E ⊕ W → ℝ) (x : W) :
    net (beginAt s W) (extra t W) g (.inl (.inr x)) = g (.inr x) := by
  simp [net,Fintype.sum_sum_type,beginAt,extra]

omit [Fintype V] in
theorem net_closed (s t : E → V) (u : V → W) (f : E → ℝ) (x : Option W) :
    net (collapse u ∘ beginAt s W) (collapse u ∘ extra t W)
      (Sum.elim f (fun w => -net (u ∘ s) (u ∘ t) f w)) x = 0 := by
  cases x with
  | none =>
    simp [net,Fintype.sum_sum_type,collapse,outer,beginAt,extra]
    simpa [net] using net_zero (u ∘ s) (u ∘ t) f
  | some x => simp [net_point]

end LinearArboricity.Balance
