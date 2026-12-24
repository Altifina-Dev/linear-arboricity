import LinearArboricity.PaymentMove

/-! Payment bounds stated for a concrete stage. The protected
intervals include both the fixed measures and the post-split tests. -/

open Finset SimpleGraph Real
open scoped Classical

namespace LinearArboricity.Payment
open Body Scale Waiting Splitting

universe u

variable {V : Type u} [Fintype V]
variable {b : Setup V} {i : b.Time} {s : Position b i.val}
    {A W : Finset (Finset V)} {c : ColorsAt b i s A}

open Job

structure PaymentBounds (z : Moves c W) : Prop where
  balance : ∀ j k, ∑ v ∈ (c.T j).A, tokens z.p z.x j k v =
    ∑ v ∈ (c.T j).B, tokens z.p z.x j k v
  units : ∀ w w', w ≠ w' → Disjoint (Transfer.mark c.M (edge (z.x w)))
    (Transfer.mark c.M (edge (z.x w')))
  one : ∀ v, ∑ j, ∑ k, loss z.p z.x j k v ≤ 1
  intervals : ∀ Y ∈ z.U, ((Y ∩ blocked c.M z.x).card:ℝ) ≤
    (40960 * b.C) * fee b.d b.w i.val * Transfer.width b.d
  small : ∀ j : b.BodyID, (verts j.val).card ≤ b.d^3 → ∀ k,
    (∑ v, (loss z.p z.x j k v:ℝ)) ≤ L3 b.d * Body.weight b.d j.val / b.d
  large : ∀ j : b.BodyID, b.d^3 < (verts j.val).card → ∀ k,
    (∑ v, (loss z.p z.x j k v:ℝ)) ≤ (verts j.val).card / L4 b.d ^ 3
  free : ∀ j k v, (∑ u ∈ (c.T j).R.neighborFinset v, (loss z.p z.x j k u:ℝ)) ≤
    2 * b.quota i / L4 b.d
  pool : ∀ (j : b.BodyID) k v, (∑ u ∈ (b.Q i j.val).neighborFinset v,
    (loss z.p z.x j k u:ℝ)) ≤ b.time i / L4 b.d

theorem Moves.bounds (z : Moves c W) : PaymentBounds z := by
  refine ⟨z.paid.equal,fun w w' hn => disjoint_left.mpr fun _ h h' =>
    hn (z.paid.separate h h'),z.paid.only_one,?_,?_,?_,?_,?_⟩
  · intro Y hY
    refine le_trans (z.paid.interval hY) (le_of_eq ?_)
    ring
  · intro j hj k
    rw [← Nat.cast_sum,z.paid.total]
    rw [← c.frame.body j] at hj ⊢
    exact (z.paid.inputs.data j).singles hj k
  · intro j hj k
    rw [← Nat.cast_sum,z.paid.total]
    rw [← c.frame.body j] at hj ⊢
    refine le_trans (single_le_sum (f := fun a => ((c.T j).cost a:ℝ))
      (fun _ _ => Nat.cast_nonneg _) (mem_univ k)) ?_
    exact (z.paid.inputs.data j).sum_large (not_le.mpr hj)
  · intro j k v
    exact z.paid.neighborhood j k false v
  · intro j k v
    rw [← c.frame.reserve]
    exact z.paid.neighborhood j k true v

/-- Lemma 10.1. The factor K₀ is 40960 times the fixed splitting
constant. The partition into intervals is returned with the payments. -/
theorem stage_payments (c : ColorsAt b i s A) (ha : Watch b.d 5 A)
    (hw : Watch b.d 5 W) :
    ∃ z : Moves c W, PaymentBounds z ∧ Protect.Intervals
      (Sum.elim (Sum.elim (b.measure A) (Protect.exterior W)) (colorMeasure c.T))
      b.d 8 z.U := by
  have hp := (b.measures ha).combine hw.measures (by exact_mod_cast b.transfer.two)
  have hin := c.frame.inputs b.low b.high (b.scales.base i.val).positive_cost
    (b.scales.small c.frame.index) b.scales.iota_bound
  have hboth := hp.combine (hin.protection c.frame.supported) (by exact_mod_cast b.transfer.two)
  obtain ⟨U,hu⟩ := hboth.intervals b.transfer
  obtain ⟨p,x,hx⟩ := choose_payments hin (c.frame.tests b.transfer c.split.receiver hu)
  have hm (j k) : ∑ v ∈ c.X ∪ blocked c.M x, ((c.T j).tag k v:ℝ) ≤
      3 * iota b.w * Body.weight b.d (c.T j).J := by
    refine hx.after_tags j k ((hx.protected_mass hboth hu (Sum.inr (j,k))).trans ?_)
    change 8192 * (10*b.C * fee b.d b.w i.val) * colorSize c.T b.d (j,k) ≤ _
    have hn : 0 ≤ colorSize c.T b.d (j,k) :=
      mul_nonneg (by norm_num) ((c.frame.shape j).weight_pos b.large).le
    exact mul_le_mul_of_nonneg_right (by
      linarith only [b.scales.current c.frame.index,b.scales.iota_pos]) hn
  let z : Moves c W := ⟨U,p,x,hx,hx.receive (c.frame.ready (fun _ _ h => h.1)
    c.split.receiver c.fresh),fun a => hx.protected_mass hboth hu (Sum.inl a),hm⟩
  exact ⟨z,z.bounds,hu⟩

end LinearArboricity.Payment
