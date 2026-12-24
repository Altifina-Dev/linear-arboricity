import LinearArboricity.FullPayTests

/-! Lemma 10.1 with arbitrary additional protected measures. One
decision about the payments supplies the interval and cancellation
bounds for every family. -/

open Finset SimpleGraph Real
open scoped Classical

namespace LinearArboricity.Payment
open Body Scale Waiting Splitting

universe u

variable {V : Type u} [Fintype V] {b : Setup V} {i : b.Time} {s : Position b i.val}
    {A W : Finset (Finset V)} {c : ColorsAt b i s A}

open Job

variable {I : Type*} [Fintype I] {μ : I → V → ℝ} {N : I → ℝ}

theorem stage_payments_with_seven (c : ColorsAt b i s A) (ha : Watch b.d 5 A)
    (hw : Watch b.d 5 W) (hμ : Protect.Measures μ N 7 b.d) :
    ∃ z : Moves c W, PaymentBounds z ∧ Protect.Intervals μ b.d 8 z.U ∧
      Protect.Intervals (payMeasures c W) b.d 8 z.U := by
  have hd : 2 ≤ b.d := by exact_mod_cast b.transfer.two
  have all := (payment_measures c ha hw).combine hμ hd
  obtain ⟨U,hu⟩ := all.intervals b.transfer
  have hs : Protect.Intervals (payMeasures c W) b.d 8 U :=
    ⟨hu.size,hu.overlap,fun a => hu.cover (.inl a)⟩
  have he : Protect.Intervals μ b.d 8 U :=
    ⟨hu.size,hu.overlap,fun a => hu.cover (.inr a)⟩
  have hp := (b.measures ha).combine hw.measures hd
  have hin := c.frame.inputs b.low b.high (b.scales.base i.val).positive_cost
    (b.scales.small c.frame.index) b.scales.iota_bound
  have hboth := hp.combine (hin.protection c.frame.supported) hd
  have ht := payment_original hs
  obtain ⟨p,x,hx⟩ := choose_payments hin (c.frame.tests b.transfer c.split.receiver hu)
  have hm (j k) : ∑ v ∈ c.X ∪ blocked c.M x, ((c.T j).tag k v:ℝ) ≤
      3 * iota b.w * Body.weight b.d (c.T j).J := by
    refine hx.after_tags j k ((hx.protected_mass hboth ht (Sum.inr (j,k))).trans ?_)
    change 8192 * (10*b.C * fee b.d b.w i.val) * colorSize c.T b.d (j,k) ≤ _
    have hn : 0 ≤ colorSize c.T b.d (j,k) :=
      mul_nonneg (by norm_num) ((c.frame.shape j).weight_pos b.large).le
    exact mul_le_mul_of_nonneg_right (by
      linarith only [b.scales.current c.frame.index,b.scales.iota_pos]) hn
  let z : Moves c W := ⟨U,p,x,hx,hx.receive (c.frame.ready (fun _ _ h => h.1)
    c.split.receiver c.fresh),fun a => hx.protected_mass hboth ht (Sum.inl a),hm⟩
  exact ⟨z,z.bounds,he,hs⟩

theorem stage_payments_with (c : ColorsAt b i s A) (ha : Watch b.d 5 A)
    (hw : Watch b.d 5 W) (hμ : Protect.Measures μ N 6 b.d) :
    ∃ z : Moves c W, PaymentBounds z ∧ Protect.Intervals μ b.d 8 z.U ∧
      Protect.Intervals (payMeasures c W) b.d 8 z.U := by
  have hd : 2 ≤ b.d := by exact_mod_cast b.transfer.two
  exact stage_payments_with_seven c ha hw (N := N)
    ⟨hμ.range,hμ.bound,hμ.large,fun v => (hμ.overlap v).trans
      (Nat.pow_le_pow_right (by omega : 0 < b.d) (by decide : 6 ≤ 7))⟩

end LinearArboricity.Payment
