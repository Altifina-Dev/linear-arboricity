import LinearArboricity.PaymentBlocked
import LinearArboricity.PaymentThreshold

/-! Composition of the main stages and the two primed calls.
Both old cycle reports and the original exterior sets are tracked
until the final receiver is fixed. -/

open Finset SimpleGraph Real
open scoped Classical

namespace LinearArboricity.Payment.Prime

open Body Scale Waiting Splitting Terminal

universe u

variable {V : Type u} [Fintype V] {I : Type u} [Fintype I] {d p k : ℕ}
    {G H L M : SimpleGraph V} {X Y : Finset V}
    {A : Finset (Finset V)} {a : V → V → ℕ}
    {μ : I → V → ℝ} {N : I → ℝ} {K η : ℝ}


variable {D : ℕ} {ε : ℝ} {b : Setup V} {P : Result b}

lemma old_watch (f : Run b P (guards b)) : Watch b.d 6 (f.A ∪ b.A) := by
  refine ⟨?_,fun v => ?_⟩
  · intro X hx
    rcases mem_union.mp hx with hx | hx
    · exact f.watch.size X hx
    · exact (pow_le_pow_right₀ b.large.sizes.log_degree.le (by decide : 12 ≤ 201)).trans
        (b.sampling.tests.trans (b.exterior.size X hx).1)
  · rw [filter_union]
    have hh := b.sampling.degree
    refine (card_union_le _ _).trans ((Nat.add_le_add (f.watch.overlap v)
      (b.exterior.overlap v)).trans ?_)
    have hl := Nat.pow_le_pow_right (show 0 < b.d by omega) (by decide : 3 ≤ 5)
    rw [show 6 = 5+1 by rfl,pow_succ]
    exact (by omega : b.d^5 + b.d^3 ≤ b.d^5 * 2).trans
      (Nat.mul_le_mul_left _ (by omega))

abbrev Pass (f : Run b P (guards b)) (K : ℝ) :=
  Painted (host f.last) f.last.remaining f.last.L f.last.M f.last.X
    (f.A ∪ b.A) (size b) b.n K

lemma finish (h : Ready D ε K b) (g : Procedure.{u} D ε K)
    (f : Run b P (guards b)) : Nonempty (Pass f K) := by
  obtain ⟨a,ha⟩ := local_ranks f h.narrow h.large
  have hi := b.scales.iota_pos
  exact paint g h.floor h.next
    ((lower_margin b).trans (by linarith only [hi]))
    (h.loss.trans (by linarith only [hi]))
    (h.loss.trans (by linarith only [b.scales.iota_bound]))
    h.large (small_size b) rfl (Stage.minimum_power _) b.schedule.remainder.1
    b.schedule.remainder.2 (in_host f.last) ha f.last.unused f.last.fit
    (residue_blocked f) (old_watch f)

lemma held (h : Ready D ε K b) {f : Run b P (guards b)} (p : Pass f K) :
    Loss f.last.X p.Z (f.A ∪ b.A) (iota b.w/2) := by
  refine p.previous.relax (Subset.refl _) ?_
  rw [mul_div_assoc]
  linarith only [h.loss]

lemma reports (h : Ready D ε K b) {f : Run b P (guards b)} (p : Pass f K)
    (i : b.Time) : P i (f.last.F i) p.Z :=
  f.reports p.grows ((held h p).relax subset_union_left le_rfl) i

lemma exterior (h : Ready D ε K b) {f : Run b P (guards b)} (p : Pass f K) :
    Cycles.Preserved b.L₀ b.M₀ (p.B ⊔ p.U) b.X₀ p.Z b.A := by
  have he : Transfer.Receiver b.G p.B p.U p.Z :=
    { p.receiver with sub := p.receiver.sub.trans (host_le f.last) }
  have ho := b.ready.history.final
  refine preserved he ((ho.2.2.2.trans f.last.grows).trans p.mono) b.initial
    ((ho.2.1.trans f.last.history.old).trans p.grows) ?_
  have h1 : Loss b.X₀ b.X₁ b.A (8/log b.d^2) := by
    intro W hw
    have hl := b.ready.history.increment b.transfer b.identity b.schedule (Sum.inl ⟨W,hw⟩)
    change ∑ v ∈ b.X₁ \ b.X₀, Protect.indicator W v ≤ 8 / log b.d ^ 2 * W.card at hl
    rw [Protect.indicator_sum] at hl
    exact hl
  have h2 : Loss b.X₁ f.last.X b.A (iota b.w/4) := by
    intro W hw
    let j : ↥b.A := ⟨W,hw⟩
    have hh := f.last.history.total (f.last.limits le_rfl) (Sum.inl (Sum.inl j))
      (show 0 ≤ (W.card:ℝ) from Nat.cast_nonneg _)
    change ∑ v ∈ f.last.X \ b.X₁, Protect.indicator W v ≤ iota b.w / 4 * W.card at hh
    rw [Protect.indicator_sum] at hh
    exact hh
  have h3 := (held h p).relax subset_union_right le_rfl
  have hu := (h1.follow h2).follow h3
  intro W hw
  refine (hu W hw).trans ?_
  rw [mul_comm _ (W.card:ℝ),div_eq_mul_one_div (W.card:ℝ)]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  have ht := b.scales.coarse b.transfer
  linarith only [ht,b.scales.iota_bound,one_div_pos.mpr b.transfer.pos]

end LinearArboricity.Payment.Prime
