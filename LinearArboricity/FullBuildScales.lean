import LinearArboricity.FullBuildParams
import LinearArboricity.FullLedgerOutput

/-! Uniform choices for the marked stages. Fix the auxiliary scale before
choosing the bound on marks, and keep both independent of the degree. -/

open Finset SimpleGraph Real
open scoped Classical

namespace LinearArboricity.Sockets

open Payment

universe u


open Waiting (iota)

private lemma mark_rate {w δ : ℝ} (hw : 1 < w)
    (hu : δ ≤ 1 / (2*w)) (i : ℕ) :
    δ * Payment.sep w i ≤ 1 / 2 := by
  have he : exponent i ≤ 1 := by
    unfold exponent
    have hh : (4:ℝ) ≤ i+4 := le_add_of_nonneg_left (Nat.cast_nonneg _)
    linarith only [one_div_le_one_div_of_le (by norm_num) hh]
  have hs : (Payment.sep w i : ℝ) ≤ w := (sep_bounds hw i).1.trans
    ((Real.rpow_le_rpow_of_exponent_le hw.le he).trans_eq (Real.rpow_one _))
  have hw' := zero_lt_one.trans hw
  refine (mul_le_mul hu hs (by positivity) (by positivity)).trans_eq ?_
  field_simp

structure StageBound (θ ρ w δ : ℝ) (d : ℕ) : Prop where
  scales : Scales d w (10*100000)
  constant : 100000 ≤ w
  result : ∀ {V : Type u} [Fintype V] [Nonempty V] (b : Setup V),
    b.θ = θ → b.ρ = ρ → b.w = w → b.C = 100000 → b.d = d →
    Splitting.LargeWalk b.d → Transfer.Large Endgame.power b.d →
    ∀ {σ : Spec V} {S T : Bag V} {Y : b.Time → Bag V} {u₀ : Dir V},
      Series S T Y → Ready σ u₀ b.o δ b.n b.R T →
      (∀ i, Ready σ u₀ b.o δ (b.ks.get i) (b.E i) (Y i)) →
      (∀ i, ∀ e ∈ Y i, e ∉ b.G.edgeSet) →
      Cycles.MarkedOutput σ S b.G b.A b.q b.d b.θ b.L₀ b.M₀ b.X₀ b.ks b.n

theorem stage_bound (main : CompleteMain.{u}) (prime : Prime.Marked.Splits.{u})
    {θ ρ : ℝ} (ht : 0 < θ) (ht' : θ < 1 / 10) (hp : 0 < ρ) (hp' : ρ < 1 / 10) :
    ∃ (w δ : ℝ), 0 < δ ∧ ∃ D : ℕ, ∀ d ≥ D, StageBound.{u} θ ρ w δ d := by
  obtain ⟨W₀,d₀,h₀⟩ := eventually_marked prime ht (by linarith only [ht'])
  obtain ⟨W₁,h₁⟩ := large_scales (10*100000) (by norm_num)
  let R := exp ((1/(Body.eta ρ θ/8))^4)
  let w := max (max W₀ W₁) (max 100000 R)
  have ⟨⟨hw₀,hw₁⟩,hc,hwR⟩ : (W₀ ≤ w ∧ W₁ ≤ w) ∧ 100000 ≤ w ∧ R ≤ w := by
    simpa only [max_le_iff] using (show max (max W₀ W₁) (max 100000 R) ≤ w from le_rfl)
  have hw : 1 < w := by linarith only [hc]
  have hi : 0 < iota w := Real.rpow_pos_of_pos (Real.log_pos hw) _
  let δ := min (1 / (2*w)) ((32*iota w)^4)
  have hδ : 0 < δ := by unfold δ; positivity
  refine ⟨w,δ,hδ,max d₀ ⌈exp w⌉₊,?_⟩
  intro d hd
  obtain ⟨hd₀,hde⟩ := max_le_iff.mp hd
  have hlog : w ≤ log d := by
    have h := Real.log_le_log (exp_pos w) ((Nat.le_ceil _).trans (Nat.cast_le.mpr hde))
    rwa [Real.log_exp] at h
  refine ⟨h₁ w hw₁ d hlog,hc,?_⟩
  intro V _ _ b he hr hw' hC hd' walk transfer σ S T Y u₀ ser rt ready disj
  have hu := Prime.small_iota b (show 0 < Body.eta ρ θ / 8 from
    div_pos (Body.eta_pos hp ht) (by norm_num)) (hwR.trans_eq hw'.symm)
  have par : Endgame.Parameters b := by
    refine ⟨he.symm ▸ ht,he.symm ▸ ht',hr.symm ▸ hp,hr.symm ▸ hp',hC.ge,walk,transfer,?_⟩
    rw [hr,he]
    linarith only [hu]
  have bound (i : b.Time) : δ * Payment.sep b.w i.val ≤ 1 / 2 := by
    rw [hw']
    exact mark_rate hw (min_le_left _ _) i.val
  refine h₀ b he (hw₀.trans_eq hw'.symm) (hd₀.trans_eq hd'.symm)
    (main b par hδ bound ready disj) ser rt.1 (rt.2.weaken ?_)
  have hn : (b.n : ℝ) ≤ Prime.size b :=
    Nat.cast_le.mpr (by unfold Prime.size; omega)
  rw [hw']
  exact add_le_add (mul_le_mul (min_le_right _ _) hn (by positivity) (by positivity)) (by norm_num)

end LinearArboricity.Sockets
