import LinearArboricity.CutTransferAssignSolve
import LinearArboricity.CutTransferAssignScale

/-! The lottery on pool edges, followed by simultaneous solutions of the matching problems. -/

open Finset Real
open scoped Classical

namespace LinearArboricity.Cut.Assign

open LocalLemma

variable {I J : Type*} [Fintype I] [Fintype J] {X : I → Type*} [∀ i, Fintype (X i)]
    {b t ε γ : ℝ}

open Body Scale

variable {d : ℕ}

structure Problems (X : I → Type*) [∀ i, Fintype (X i)] (w : Offer X → ℝ) (d : ℕ) : Prop where
  left : ∀ i u, L3 d^2 * (1-2/L3 d^18) ≤ ∑ v, expected w i u v ∧
    ∑ v, expected w i u v ≤ L3 d^2 * (1+2/L3 d^18)
  right : ∀ i v, L3 d^2 * (1-2/L3 d^18) ≤ ∑ u, expected w i u v ∧
    ∑ u, expected w i u v ≤ L3 d^2 * (1+2/L3 d^18)
  ratio : ∀ i, Expands (expected w i) (unitSide (X i)) (unitSide (X i)) (rate d)

variable {U V : I → Type*} {D : ∀ i, U i → V i → ℝ}
    {L : ∀ i, Side (U i) (X i)} {R : ∀ i, Side (V i) (X i)}
    {σ : I → ℝ} {w : Offer X → ℝ} {tag : Offer X → J}

noncomputable def odds (D : ∀ i, U i → V i → ℝ)
    (L : ∀ i, Side (U i) (X i)) (R : ∀ i, Side (V i) (X i))
    (σ : I → ℝ) (d : ℕ) (p : Offer X) :=
  L3 d ^ 2 / σ p.1 * D p.1 ((L p.1).row p.2.1) ((R p.1).row p.2.2)

omit [Fintype I] in
theorem problems (hσ : ∀ i, 0 < σ i)
    (hl : ∀ i x, (L i).mass x = 1/σ i) (hr : ∀ i x, (R i).mass x = 1/σ i)
    (hc : ∀ i, Balanced (D i) (L i) (R i) (2/L3 d^18))
    (he : ∀ i, Expands (D i) (L i) (R i) (1/L2 d^2100/200)) :
    Problems X (odds D L R σ d) d := by
  constructor
  · intro i u
    have hh := (hc i).left u
    have h₁ := mul_le_mul_of_nonneg_left hh.1 (sq_nonneg (L3 d))
    have h₂ := mul_le_mul_of_nonneg_left hh.2 (sq_nonneg (L3 d))
    have hg : ∑ v, expected (odds D L R σ d) i u v =
        L3 d^2 * level (D i) (R i) univ ((L i).row u) := by
      rw [level,mul_sum]
      exact sum_congr rfl fun v _ ↦ by
        simp only [expected,odds,hr]
        ring
    rw [hg]
    exact ⟨h₁,h₂⟩
  · intro i v
    have hh := (hc i).right v
    have h₁ := mul_le_mul_of_nonneg_left hh.1 (sq_nonneg (L3 d))
    have h₂ := mul_le_mul_of_nonneg_left hh.2 (sq_nonneg (L3 d))
    have hg : ∑ u, expected (odds D L R σ d) i u v =
        L3 d^2 * level (transpose (D i)) (L i) univ ((R i).row v) := by
      rw [level,mul_sum]
      exact sum_congr rfl fun u _ ↦ by
        simp only [expected,odds,hl,transpose]
        ring
    rw [hg]
    exact ⟨h₁,h₂⟩
  · intro i
    have hp := hσ i
    have hh := (he i).rescale (D := expected (odds D L R σ d) i) (hl i) (hr i)
      (by positivity) (show 0 ≤ L3 d^2/σ i by positivity) (fun _ _ ↦ rfl)
    rw [show 1/L2 d^2100/200*(L3 d^2/σ i)/(1/σ i) = rate d by
      unfold rate
      rw [div_div_eq_mul_div,div_one,mul_assoc,div_mul_cancel₀ _ hp.ne']] at hh
    exact hh

omit [Fintype J] in
theorem capacity (g : Growth 60000000 d) (hd : Ready d)
    {k : ℝ} (ht : 0 < t) (hk : k ≤ 2*t)
    (hp : ∀ u, 0 ≤ w u) (hw : ∀ u, w u ≤ L3 d^2 / tau d * (L2 d^24/t))
    (hc : ∀ j, ((univ.filter fun u ↦ tag u = j ∧ 0 < w u).card : ℝ) ≤ 44*tau d^2*k) :
    Law tag w := by
  have ha := hd.pos
  have hb : 2 ≤ L3 d := (g.one 3).trans (Nat.le_ceil _)
  have hl : 1 ≤ L3 d := by linarith only [hb]
  have h₃ := zero_lt_one.trans_le hl
  have hτ : 0 < tau d := by unfold tau; positivity
  refine ⟨hp, fun j ↦ ?_⟩
  let S := univ.filter fun u ↦ tag u = j ∧ 0 < w u
  have he : ∑ u ∈ univ.filter (fun u ↦ tag u = j), w u = ∑ u ∈ S, w u := by
    refine (sum_subset ?_ ?_).symm
    · exact fun _ h ↦ mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2.1⟩
    intro u hu hn
    exact le_antisymm (not_lt.mp fun h ↦ hn (mem_filter.mpr ⟨mem_univ _,
      (mem_filter.mp hu).2,h⟩)) (hp u)
  rw [he]
  refine le_trans (sum_le_sum (s := S) (fun u _ ↦ hw u)) ?_
  rw [sum_const,nsmul_eq_mul]
  have hh := (hc j).trans (mul_le_mul_of_nonneg_left hk (by positivity))
  refine le_trans (mul_le_mul_of_nonneg_right hh (by positivity)) ?_
  have hi : 88 * L2 d^24 ≤ L3 d^6 := by
    have h₂ : 88 ≤ L2 d^2 :=
      (by norm_num : (88:ℝ) ≤ 16^2).trans (pow_le_pow_left₀ (by norm_num) hd.scale _)
    refine le_trans (mul_le_mul_of_nonneg_right h₂ (pow_nonneg ha.le _)) ?_
    rw [← pow_add]
    exact ((pow_le_pow_right₀ hd.one (by decide : 2+24 ≤ 60000000)).trans
      g.two_le).trans (le_self_pow₀ hl (by decide))
  unfold tau
  field_simp
  linarith only [hi]

theorem assign_pool (g : Growth 60000000 d) (hd : Ready d)
    (hi : Fintype.card I ≤ 2*d) (hn : ∀ i, Fintype.card (X i) ≤ 2*n0 d)
    {k : ℝ} (ht : 0 < t) (hk : k ≤ 2*t)
    (hσ : ∀ i, tau d ≤ σ i)
    (hl : ∀ i x, (L i).mass x = 1/σ i) (hr : ∀ i x, (R i).mass x = 1/σ i)
    (hc : ∀ i, Balanced (D i) (L i) (R i) (2/L3 d^18))
    (he : ∀ i, Expands (D i) (L i) (R i) (1/L2 d^2100/200))
    (hp : ∀ i u v, 0 ≤ D i u v) (hw : ∀ i u v, D i u v ≤ L2 d^24/t)
    (hf : ∀ j, ((univ.filter fun p : Offer X ↦ tag p = j ∧
        0 < D p.1 ((L p.1).row p.2.1) ((R p.1).row p.2.2)).card : ℝ) ≤ 44*tau d^2*k) :
    ∃ F : ∀ i, X i → X i → Prop, (∀ i, Join.Solves (F i)) ∧
      (∀ i u v, F i u v → 0 < D i ((L i).row u) ((R i).row v)) ∧
      ∀ i u v j a b, F i u v → F j a b → tag ⟨i,u,v⟩ = tag ⟨j,a,b⟩ →
        (⟨i,u,v⟩ : Offer X) = ⟨j,a,b⟩ := by
  have hb : 2 ≤ L3 d := (g.one 3).trans (Nat.le_ceil _)
  have h₃ : 0 < L3 d := by linarith only [hb]
  have hτ : 0 < tau d := by unfold tau; positivity
  have hs i := hτ.trans_le (hσ i)
  have sc := assignment_scale g hd
  let w := odds D L R σ d
  have hh : Problems X w d := problems hs hl hr hc he
  have hx (p : Offer X) (h : 0 < w p) :
      0 < D p.1 ((L p.1).row p.2.1) ((R p.1).row p.2.2) :=
    pos_of_mul_pos_right h (div_nonneg (sq_nonneg _) (hs _).le)
  have ha : Law tag w := by
    refine capacity g hd ht hk ?_ ?_ ?_
    · exact fun p ↦ mul_nonneg (div_nonneg (sq_nonneg _) (hs _).le) (hp _ _ _)
    · exact fun p ↦ mul_le_mul (div_le_div_of_nonneg_left (sq_nonneg _) hτ (hσ _))
        (hw _ _ _) (hp _ _ _) (by positivity)
    · intro j
      refine le_trans (Nat.cast_le.mpr (card_le_card ?_)) (hf j)
      intro p hv
      obtain ⟨hu,hj,hp⟩ := mem_filter.mp hv
      exact mem_filter.mpr ⟨hu,hj,hx _ hp⟩
  have hw' (z : ℝ) (hz : L3 d^2 * (1-2/L3 d^18) ≤ z ∧ z ≤ L3 d^2 * (1+2/L3 d^18)) :
      L3 d^2 * (1-tol d) ≤ z ∧ z ≤ L3 d^2 * (1+tol d) := by
    constructor <;> linarith only [hz.1,hz.2,mul_le_mul_of_nonneg_left sc.close (sq_nonneg (L3 d))]
  have hu' (i) : log (Fintype.card (X i)) ≤ L2 d^10000 := by
    rcases Nat.eq_zero_or_pos (Fintype.card (X i)) with he | he
    · simp only [he,Nat.cast_zero,Real.log_zero]
      exact pow_nonneg hd.pos.le _
    · exact scale_order hd he (hn i)
  obtain ⟨F,hF,hg,hu⟩ := ha.solve (fun i v ↦ hw' _ (hh.right i v))
    (fun i u ↦ hw' _ (hh.left i u)) hh.ratio sc.mix
    hu' sc.degree sc.positive
    (by linarith only [sc.half]) sc.error sc.ratio sc.risk
    (scale_cost g hd (fun i ↦ Fintype.card (X i)) hn hi)
  exact ⟨F,hF,fun i u v h ↦ hx ⟨i,u,v⟩ (hg i u v h),hu⟩

end LinearArboricity.Cut.Assign
