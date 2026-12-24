import LinearArboricity.DenseBalanced

/-! Uniform reduction to corrections after the sparse initial marks. -/

open scoped Classical
open Finset

namespace LinearArboricity.Dense.Template

universe u

/-- After labeling and marking, adjust the edges inside the layers. -/
def BalancedAdjustment : Prop :=
  ∃ μ : ℝ, 0 < μ ∧ μ ≤ 1 / 20 ∧ ∃ N : ℕ, ∀ {V : Type u} [Fintype V] [Nonempty V]
    {m n q : ℕ} [NeZero n], N ≤ m →
    ∀ {H : SimpleGraph V} {U : Finset V} {T I : Fin q → Finset V}
      {p : Fin q → V → V} {f : Frame U q n} {F : Fin q → SimpleGraph V} {ω : Placement n},
      Prepared H U T I p m n μ f F → Balanced H f T I F m μ ω →
        ∃ K, Adjusted H U f.layers T I F K

theorem adjustment_of_balanced (h : BalancedAdjustment.{u}) : LayerAdjustment.{u} := by
  obtain ⟨μ, hpos, hμ, N, ha⟩ := h
  obtain ⟨M, hM⟩ := exists_nat_gt (4000000 / μ ^ 4)
  obtain ⟨L, hL⟩ := exists_nat_gt (1 / μ)
  refine ⟨μ, hpos, by linarith only [hμ], max N (max M L), ?_⟩
  intro V fV nV m n q hn hm H U T I p f F hp
  obtain ⟨hN, hM', hL'⟩ := show N ≤ m ∧ M ≤ m ∧ L ≤ m by omega
  have hw : 1 ≤ μ * m := by
    exact (div_lt_iff₀' hpos).mp (hL.trans_le (Nat.cast_le.mpr hL')) |>.le
  have hb : 4000000 < μ ^ 4 * m :=
    (div_lt_iff₀' (by positivity : 0 < μ ^ 4)).mp (hM.trans_le (Nat.cast_le.mpr hM'))
  obtain ⟨ω, hω⟩ := hp.balanced ⟨hμ, hw⟩ hb
  exact ha hN hp hω

theorem layouts_of_balanced (h : BalancedAdjustment.{u}) : TemplateLayouts.{u} :=
  layouts_of_adjustment (adjustment_of_balanced h)

theorem extension_of_balanced (h : BalancedAdjustment.{u}) : DenseExtension.{u} :=
  extension_of_adjustment (adjustment_of_balanced h)

end LinearArboricity.Dense.Template
