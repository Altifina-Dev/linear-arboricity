import LinearArboricity.FullBuildLarge
import LinearArboricity.FullStoredOutput

/-! Uniform parameters for all stored windows and the strict selection. The degree threshold is
taken after the socket density and separation parameters are fixed. -/

open Finset SimpleGraph Real
open scoped Classical

namespace LinearArboricity.Sockets

open Payment

universe u

open Waiting (iota)

private lemma stored_rate {w δ : ℝ} (hw : 1 < w)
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

theorem stage_bound_stored (prime : Prime.Marked.Splits.{u})
    {θ ρ : ℝ} (ht : 0 < θ) (ht' : θ < 1 / 10) (hp : 0 < ρ) (hp' : ρ < 1 / 10) :
    ∃ (w δ : ℝ), 0 < δ ∧ ∃ D : ℕ, ∀ d ≥ D, StageBound.{u} θ ρ w δ d := by
  obtain ⟨W₀,d₀,h₀⟩ := eventually_stored prime ht (by linarith only [ht'])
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
    exact stored_rate hw (min_le_left _ _) i.val
  refine h₀ b he (hw₀.trans_eq hw'.symm) (hd₀.trans_eq hd'.symm)
    (fun i s _ ha => Channel.refine_stage par s ha (bound i) (ready i) (disj i))
    ser rt.1 (rt.2.weaken ?_)
  have hn : (b.n : ℝ) ≤ Prime.size b :=
    Nat.cast_le.mpr (by unfold Prime.size; omega)
  rw [hw']
  exact add_le_add (mul_le_mul (min_le_right _ _) hn (by positivity) (by positivity)) (by norm_num)

theorem uniform_stored (prime : Prime.Marked.Splits.{u})
    {θ ρ : ℝ} (ht : 0 < θ) (ht' : θ < 1 / 10) (hp : 0 < ρ) (hp' : ρ < 1 / 10) :
    ∃ (w δ : ℝ), 0 < δ ∧ ∃ D : ℕ, ∀ d ≥ D, Uniform.{u} θ ρ w δ d := by
  obtain ⟨w,δ,hδ,A,hA⟩ := stage_bound_stored prime ht ht' hp hp'
  obtain ⟨B,hB⟩ := Cover.eventually_ready
  obtain ⟨C,hC⟩ := Scale.ready_eventually ht
  obtain ⟨D,hD⟩ := Sampling.large_eventually ht
  obtain ⟨E,hE⟩ := Body.eventually_threshold hp ht
  obtain ⟨F,hF⟩ := Pool.eventually_large
  obtain ⟨I,hI⟩ := Transfer.eventually_large 4
  obtain ⟨J,hJ⟩ := Transfer.eventually_large 8
  obtain ⟨K,hK⟩ := Transfer.eventually_large Endgame.power
  obtain ⟨M,hM⟩ := Scale.eventually_growth (40 * (20 * Transfer.r0 + 1000))
  refine ⟨w,δ,hδ,max (max (max A B) (max C D)) (max (max E F) (max (max I J) (max K M))),?_⟩
  intro d hd
  simp only [max_le_iff] at hd
  obtain ⟨⟨⟨a,b⟩,c,e⟩,⟨f,g⟩,⟨i,j⟩,k,m⟩ := hd
  exact ⟨hA d a,(hB d b).1,hC d c,hD d e,hE d f,hF d g,hI d i,hJ d j,hK d k,hM d m⟩

end LinearArboricity.Sockets
