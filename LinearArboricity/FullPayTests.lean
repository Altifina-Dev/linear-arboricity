import LinearArboricity.FullPaySides

/-! All tests needed for the payments fit in seven powers of the
degree. Group the two smaller families first. This leaves room for
an arbitrary extra family of the same overlap at exponent eight. -/

open Finset SimpleGraph Real
open scoped Classical

namespace LinearArboricity.Payment
open Body Scale Waiting Splitting

universe u

variable {V : Type u} [Fintype V] {b : Setup V} {i : b.Time} {s : Position b i.val}
    {A W : Finset (Finset V)} {c : ColorsAt b i s A}

noncomputable def payMeasures (c : ColorsAt b i s A) (W : Finset (Finset V)) :=
  Sum.elim (b.measure A) (Sum.elim (Protect.exterior W)
    (Sum.elim (colorMeasure c.T) (colorSides c.T)))

noncomputable def payAmounts (c : ColorsAt b i s A) (W : Finset (Finset V)) :=
  Sum.elim (b.amount A) (Sum.elim (Protect.exteriorSize W)
    (Sum.elim (colorSize c.T b.d) (fun a => ∑ v, colorSides c.T a v)))

theorem payment_measures (c : ColorsAt b i s A) (ha : Watch b.d 5 A)
    (hw : Watch b.d 5 W) :
    Protect.Measures (payMeasures c W) (payAmounts c W) 7 b.d := by
  have hd : 2 ≤ b.d := by exact_mod_cast b.transfer.two
  have hin := c.frame.inputs b.low b.high (b.scales.base i.val).positive_cost
    (b.scales.small c.frame.index) b.scales.iota_bound
  have hs := hin.protect_sides c.frame.supported hd
  have hc := (hin.protection c.frame.supported).combine hs hd
  exact (b.measures ha).combine (hw.measures.combine hc hd) hd

variable {U : Finset (Finset V)}

/-- Both sides of every individual color use the common family. -/
theorem payment_sides (hu : Protect.Intervals (payMeasures c W) b.d 8 U) :
    Protect.Intervals (colorSides c.T) b.d 8 U :=
  ⟨hu.size,hu.overlap,fun a => hu.cover (.inr (.inr (.inr a)))⟩

theorem payment_side (hu : Protect.Intervals (payMeasures c W) b.d 8 U) (x : Bool) :
    Protect.Intervals (colorSide c.T x) b.d 8 U := by
  have h := payment_sides hu
  refine ⟨h.size,h.overlap,?_⟩
  cases x
  · exact fun a => h.cover (.inr a)
  · exact fun a => h.cover (.inl a)

theorem payment_original (hu : Protect.Intervals (payMeasures c W) b.d 8 U) :
    Protect.Intervals (Sum.elim (Sum.elim (b.measure A) (Protect.exterior W))
      (colorMeasure c.T)) b.d 8 U := by
  refine ⟨hu.size,hu.overlap,?_⟩
  rintro ((a|a)|a)
  · exact hu.cover (.inl a)
  · exact hu.cover (.inr (.inl a))
  · exact hu.cover (.inr (.inr (.inl a)))

end LinearArboricity.Payment
