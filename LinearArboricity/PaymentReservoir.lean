import LinearArboricity.PaymentRemainderCost

/-! The last pool before running the main stages. The loss of
blocked neighbors after the coarse split is measured against the
degree share of each expander. -/

open Finset SimpleGraph Real
open scoped Classical

namespace LinearArboricity.Payment.Prime

open Body Scale Waiting Splitting Terminal

universe u

variable {V : Type u} [Fintype V] {I : Type u} [Fintype I] {d p k : ℕ}
    {G H L M : SimpleGraph V} {X Y : Finset V}
    {A : Finset (Finset V)} {a : V → V → ℕ}
    {μ : I → V → ℝ} {N : I → ℝ} {K η : ℝ}


variable (b : Setup V)

lemma inverse_cost : 1 / L2 b.d ≤ iota b.w := by
  have hc := b.scales.base 0
  exact (one_div_le_one_div_of_le b.transfer.pos b.large.log).trans
    ((hc.bound (Real.one_le_rpow b.large.growth.log_degree.le (by norm_num))).trans hc.weak)

lemma time_pos : 0 ≤ b.time b.last := by
  have hh := Pool.target_bounds (Pool.schedule_drop b.schedule b.last)
    (Pool.drop_nonempty _) b.large.tau.1 b.large.tau.2
  exact le_trans (by positivity) hh.1

lemma expander_light {J : SimpleGraph V} (hj : J ∈ b.P) : Light J b.X₁ (iota b.w) := by
  have he := b.prepared.bundle.family.expander J hj
  have hl := initially_light b.large b.regular b.original
    (show J ≤ b.ambient from fun _ _ h => b.sub (b.prepared.bundle.family.sub J hj h).1) he
  have hn : Light J (b.X₁ \ b.X₀) (8 / log b.d ^ 2) := by
    intro v
    by_cases hv : v ∈ verts J
    · have hh := b.ready.neighbors J hj v
      rw [Protect.limit, max_eq_right ((log_floor b.large).trans (he.degree _ hv))] at hh
      exact hh
    · have hh : degIn J (b.X₁ \ b.X₀) v ≤ J.degree v := card_le_card inter_subset_left
      rw [degree_out hv, Nat.cast_zero, mul_zero]
      exact_mod_cast hh.trans (degree_out hv).le
  have hx := hl.union hn
  rw [union_sdiff_of_subset b.ready.history.final.2.1] at hx
  intro v
  exact (hx v).trans (mul_le_mul_of_nonneg_right
    ((b.scales.coarse b.transfer).trans (by linarith only [b.scales.iota_pos]))
    (Nat.cast_nonneg _))

lemma pool_rates {J : SimpleGraph V} (hj : J ∈ b.P) (v : V) :
    ((b.Q b.last J).degree v:ℝ) ≤ 2*b.time b.last * Body.share b.d J v ∧
    (degIn (b.Q b.last J) b.X₁ v:ℝ) ≤ 2*iota b.w*b.time b.last * Body.share b.d J v := by
  by_cases hv : v ∈ verts J
  · have hs := (b.prepared.bundle.family.expander J hj).share_le b.large.regular hv
    have hl := b.large.regular.pos
    have ht := time_pos b
    have hm : 1/L4 b.d ≤ iota b.w * Body.share b.d J v := by
      refine le_trans ?_ (mul_le_mul (inverse_cost b) hs (by positivity) b.scales.iota_pos.le)
      rw [div_mul_div_comm,one_mul,← pow_succ']
      exact one_div_le_one_div_of_le (by positivity)
        ((pow_le_pow_right₀ b.large.regular.one (by decide : 12+1 ≤ 5000)).trans
          b.large.separate)
    have hh := mul_le_mul_of_nonneg_left hm ht
    have hd := (b.pools.degree b.last J hj v hv).2
    have hb := b.pools.blocked b.last J hj v hv
    change ((b.Q b.last J).degree v:ℝ) ≤ b.time b.last * _ at hd
    change (degIn (b.Q b.last J) b.X₁ v:ℝ) ≤ b.time b.last / _ * _ + b.time b.last / _ at hb
    constructor
    · have hi := mul_le_mul_of_nonneg_left
        (mul_le_of_le_one_left (share_nonneg b.large.regular J v)
          (by linarith only [b.scales.iota_bound] : iota b.w ≤ 1)) ht
      linarith only [hi,hd,hh]
    · have hq := mul_le_mul_of_nonneg_left (expander_light b hj v)
        (div_nonneg ht b.large.regular.denom.le)
      unfold Body.share at hh ⊢
      simp only [div_eq_mul_inv] at hq hb hh ⊢
      linarith only [hq,hb,hh]
  · have hn : v ∉ verts (b.Q b.last J) := by
      intro h
      obtain ⟨w,hw⟩ := mem_verts.mp h
      exact hv (mem_verts.mpr ⟨w,b.pools.sub _ J hj hw⟩)
    have hu : degIn (b.Q b.last J) b.X₁ v ≤ (b.Q b.last J).degree v :=
      card_le_card inter_subset_left
    simp [Body.share,degree_out hv,degree_out hn,Nat.eq_zero_of_le_zero
      (hu.trans (degree_out hn).le)]

lemma aggregate_bound (X : Finset V) (v : V) {t : ℝ} (ht : 0 ≤ t)
    (h : ∀ J ∈ b.P, (degIn (b.Q b.last J) X v:ℝ) ≤ t * Body.share b.d J v) :
    (degIn (reservoir b) X v:ℝ) ≤ t := by
  have hs : (reservoir b).neighborFinset v ∩ X ⊆
      b.P.biUnion (fun J => (b.Q b.last J).neighborFinset v ∩ X) := by
    intro y hy
    obtain ⟨ha,hx⟩ := mem_inter.mp hy
    obtain ⟨Q,hq,he⟩ := (mem_neighborFinset _ _ _).mp ha
    obtain ⟨J,hj,rfl⟩ := mem_image.mp hq
    exact mem_biUnion.mpr ⟨J,hj,mem_inter.mpr ⟨(mem_neighborFinset _ _ _).mpr he,hx⟩⟩
  refine (Nat.cast_le.mpr ((card_le_card hs).trans card_biUnion_le)).trans ?_
  rw [Nat.cast_sum]
  refine (sum_le_sum h).trans ?_
  rw [← mul_sum]
  exact mul_le_of_le_one_right ht
    (b.prepared.bundle.family.mass_bound b.large.regular b.prepared.bounded v).2

lemma reservoir_degree (v : V) : ((reservoir b).degree v:ℝ) ≤ 2*b.time b.last := by
  have hh (J : SimpleGraph V) (hj : J ∈ b.P) :
      (degIn (b.Q b.last J) univ v:ℝ) ≤ 2*b.time b.last * Body.share b.d J v := by
    rw [degIn, inter_univ,card_neighborFinset_eq_degree]
    exact (pool_rates b hj v).1
  have hr := aggregate_bound b univ v (by have := time_pos b; positivity) hh
  rw [degIn,inter_univ,card_neighborFinset_eq_degree] at hr
  exact hr

lemma reservoir_blocked (v : V) :
    (degIn (reservoir b) b.X₁ v:ℝ) ≤ 2*iota b.w*b.time b.last :=
  aggregate_bound b _ _ (by have := time_pos b; have := b.scales.iota_pos; positivity)
    (fun _ hj => (pool_rates b hj v).2)

end LinearArboricity.Payment.Prime
