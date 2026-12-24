import LinearArboricity.CutTestPortScalar
import LinearArboricity.CutTransferReroute
import LinearArboricity.CutTransferUnused

/-!
The two estimates on final port counts in §11.2.1, with the constants
needed for opening cycles and bounding the load.
-/

open Finset SimpleGraph Real
open scoped Classical

namespace LinearArboricity.Cycles.StageRanks

open Cut Cut.Draw Body LinearArboricity.Scale Payment Nibble Ranks

attribute [local instance 2500] pointDec rankDec

universe u

variable {k : ℕ} {V : Type u} [Fintype V] {I Y : Type u} [Fintype Y]
    {M : SimpleGraph V} {R : I → Fin k → Y → Finset V}
    {T : I → Payment.Task Y k} {i : I} {u v : Y} {c : Fin k} {x : V}
    {d n : ℕ} {q t : ℝ} {a : Fin n → I} {l r : Fin n → Y}

variable {f : V → Bool} {P : Finset (Link V n)}

variable {X : Finset Y} {ι : ℝ}

lemma StageSize.height_strong (s : StageSize d k q) (g : Growth 60000000 d) :
    L3 d ^ 60 ≤ height d := by
  apply le_of_pow_le_pow_left₀ (by decide : 200 ≠ 0) s.pos.le
  rw [s.height_power,← pow_mul]
  exact (pow_le_pow_right₀ (by linarith only [s.three] : 1 ≤ L3 d)
      (by decide : 60 * 200 ≤ 60000000)).trans g.three_le

lemma StageSize.tau_cost (s : StageSize d k q) (g : Growth 60000000 d) :
    L2 d ^ 12 * (1/L3 d ^ 32 + 2/height d) ≤ tau d / L3 d ^ 20 := by
  have hp := s.pos
  have hl : 0 < L3 d := by linarith only [s.three]
  have ho : 1 ≤ L3 d := by linarith only [s.three]
  have hm : L2 d ^ 12 ≤ L3 d := (pow_le_pow_right₀ s.large.regular.one
    (by decide : 12 ≤ 5000)).trans s.large.sizes.two_le
  have ht : L3 d ^ 32 ≤ height d :=
    (pow_le_pow_right₀ ho (by decide : 32 ≤ 60)).trans (s.height_strong g)
  have he : 3 ≤ L3 d ^ 3 :=
    (by norm_num : (3:ℝ) ≤ 2^3).trans (pow_le_pow_left₀ (by norm_num) s.three _)
  refine le_trans (mul_le_mul hm (add_le_add le_rfl
    (div_le_div_of_nonneg_left (by norm_num) (pow_pos hl _) ht)) (by positivity) hl.le) ?_
  unfold tau
  field_simp
  linarith only [he]

lemma StageSize.port_slack (s : StageSize d k q) (g : Growth 60000000 d)
    (hh : (T i).Shape d) :
    ((verts (T i).J).card : ℝ) / L3 d ^ 32 +
      2 * (verts (T i).J).card / height d ≤
        tau d * Body.weight d (T i).J / L3 d ^ 20 := by
  have hp := s.pos
  have hl : 0 < L3 d := by linarith only [s.three]
  have he := mul_le_mul_of_nonneg_right (hh.weight_lower s.large)
    (by positivity : 0 ≤ 1/L3 d ^ 32 + 2/height d)
  have hv := mul_le_mul_of_nonneg_left (s.tau_cost g) (hh.weight_pos s.large).le
  calc
    _ = ((verts (T i).J).card:ℝ) * (1/L3 d ^ 32 + 2/height d) := by ring
    _ ≤ _ := he
    _ ≤ _ := by rw [mul_assoc]; exact hv.trans_eq (by ring)

lemma StageMatching.port_size (h : StageMatching T M R d q t a l r f P)
    (b : Post T M R d q t) (s : StageSize d k q) (a₀ : Sums T R X d t f)
    (g : Growth 60000000 d) (i : I) (c : Fin k) :
    |(∑ v ∈ (T i).A, ((leftOver P (R i c v)).card:ℝ)) - tau d * Body.weight d (T i).J| ≤
      tau d * Body.weight d (T i).J / L3 d ^ 20 := by
  have ha := a₀.region b s i c (T i).A (verts (T i).J).card (.inl ⟨.inl rfl,rfl⟩)
    (fun _ ↦ 1) (.inl rfl)
  simp only [one_mul,sum_sub_distrib,← mul_sum] at ha
  have hb : 2*tau d * (∑ v ∈ (T i).A, share d (T i).J v) = tau d * Body.weight d (T i).J := by
    rw [← (b.data i).weight_half]; ring
  rw [hb,abs_le] at ha
  have hc := h.side b i c true
  simp only [if_true,sum_sub_distrib] at hc
  have he : ∑ v ∈ (T i).A, mark (R i c) f v ≤
      ∑ v ∈ (T i).A, ((leftOver P (R i c v)).card:ℝ) :=
    sum_le_sum fun v _ ↦ sub_nonneg.mp
      ((Nat.cast_nonneg _).trans (h.more_count (R i c v)).ge)
  have hn := s.port_slack g (b.data i)
  have hp := s.pos
  rw [abs_le]
  constructor <;> linarith only [ha.1,ha.2,hc,he,hn,show
    0 ≤ 2 * ((verts (T i).J).card:ℝ) / height d by positivity]

lemma StageMatching.excess (h : StageMatching T M R d q t a l r f P)
    (b : Post T M R d q t) (i : I) (c : Fin k) (X : Finset Y) :
    ∑ v ∈ X, (((leftOver P (R i c v)).card:ℝ) - mark (R i c) f v) ≤
      4 * (verts (T i).J).card / height d := by
  let e (v) := ((leftOver P (R i c v)).card:ℝ) - mark (R i c) f v
  have he (v) : 0 ≤ e v := (Nat.cast_nonneg _).trans (h.more_count (R i c v)).ge
  have hx : ∑ v ∈ X ∩ verts (T i).J, e v = ∑ v ∈ X, e v := by
    refine sum_subset inter_subset_left ?_
    intro v hv hn
    have hh : R i c v = ∅ := by
      exact not_nonempty_iff_eq_empty.mp fun hz ↦ hn
        (mem_inter.mpr ⟨hv,b.support_location i c v hz⟩)
    simp [e,Cut.Draw.mark,leftOver,hh]
  refine hx.ge.trans ((sum_le_sum_of_subset_of_nonneg inter_subset_right (fun v _ _ ↦ he v)).trans ?_)
  rw [← (b.data i).union,sum_union (b.data i).disjoint,(b.data i).union]
  exact (add_le_add (h.side b i c true) (h.side b i c false)).trans_eq (by ring)

lemma StageMatching.blocked (h : StageMatching T M R d q t a l r f P)
    (b : Post T M R d q t) (s : StageSize d k q) (a₀ : Sums T R X d t f)
    (g : Growth 60000000 d) (i : I) (c : Fin k) (hi : 1/L3 d ^ 20 ≤ ι)
    (hx : ∑ v ∈ X, ((R i c v).card : ℝ) ≤ 3 * ι * Body.weight d (T i).J) :
    ∑ v ∈ X, ((leftOver P (R i c v)).card : ℝ) ≤ 5 * ι * tau d * Body.weight d (T i).J := by
  have he := h.excess b i c X
  rw [sum_sub_distrib] at he
  have hm := a₀.blocked b i c
  have hu := mul_le_mul_of_nonneg_left hx b.large.tau.1
  have hw := (b.data i).weight_pos b.large
  have hv := mul_le_mul_of_nonneg_left hi (mul_nonneg b.large.tau.1 hw.le)
  have hn := s.port_slack g (b.data i)
  have hl : 0 < L3 d := by linarith only [s.three]
  have ht : tol d (verts (T i).J).card ≤ ((verts (T i).J).card : ℝ)/L3 d ^ 32 := by
    unfold tol
    exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity)
      (le_mul_of_one_le_left (by positivity) (by norm_num))
  rw [← mul_div_assoc,mul_one] at hv
  simp only [mul_div_assoc] at he hn hv
  linarith only [he,hm,hu,hv,hn,ht,show 0 ≤ tol d (verts (T i).J).card by unfold tol; positivity]

lemma StageSize.vertex_slack (s : StageSize d k q) :
    L2 d ^ 12 * (tol d k + 16*(k:ℝ)/height d) ≤ 2*tau d*k/log d := by
  have hp := s.pos
  have hk := s.positive
  have hl : 0 < L3 d := by linarith only [s.three]
  have ho : 1 ≤ L3 d := by linarith only [s.three]
  have hm : L2 d ^ 12 ≤ L3 d := (pow_le_pow_right₀ s.large.regular.one
    (by decide : 12 ≤ 5000)).trans s.large.sizes.two_le
  have hd : log d ≤ L3 d := s.large.log.trans ((le_self_pow₀ s.large.regular.one
    (by decide : 12 ≠ 0)).trans hm)
  have hv : 0 < log d := zero_lt_one.trans s.large.growth.log_degree
  refine le_trans ?_ (div_le_div_of_nonneg_left (by unfold tau; positivity) hv hd)
  have hu : tol d k + 16*(k:ℝ)/height d ≤ 17*(k:ℝ) / L3 d ^ 25 := by
    have h₁ : tol d k ≤ (k:ℝ)/L3 d ^ 25 :=
      div_le_div_of_nonneg_left hk.le (by positivity)
        ((pow_le_pow_right₀ ho (by decide : 25 ≤ 32)).trans
          (le_mul_of_one_le_left (by positivity) (by norm_num)))
    have h₂ := div_le_div_of_nonneg_left (by positivity : 0 ≤ 16*(k:ℝ)) (by positivity)
      s.high_enough
    simp only [mul_div_assoc] at h₂ ⊢
    linarith only [h₁,h₂]
  refine le_trans (mul_le_mul hm hu (by unfold tol; positivity) hl.le) ?_
  have he : 17 ≤ L3 d ^ 15 :=
    (by norm_num : (17:ℝ) ≤ 2^15).trans (pow_le_pow_left₀ (by norm_num) s.three _)
  unfold tau
  field_simp
  linarith only [he]

theorem StageMatching.load_bound [Fintype I] (h : StageMatching T M R d q t a l r f P)
    (b : Post T M R d q t) (s : StageSize d k q) (a₀ : Sums T R X d t f)
    (hc : ∀ u, ((univ.filter fun i ↦ u ∈ verts (T i).J).card : ℝ) ≤ L2 d ^ 12)
    (u : Y) (hu : ∑ i, ∑ c, (R i c u).card ≤ 2*k) :
    ∑ i, ∑ c, ((leftOver P (R i c u)).card : ℝ) ≤ (1 + 1/log d) * 2 * tau d * k := by
  let S := univ.filter fun i ↦ u ∈ verts (T i).J
  let e (i) := ∑ c, mark (R i c) f u
  have he (i) (_ : i ∈ univ) (hi : i ∉ S) : e i = 0 := by
    have hh (c) : R i c u = ∅ := by
      exact not_nonempty_iff_eq_empty.mp fun hz ↦ hi
        (mem_filter.mpr ⟨mem_univ _,b.support_location i c u hz⟩)
    simp [e,Cut.Draw.mark,hh]
  have hv : ∑ i ∈ S, ∑ c, ((R i c u).card:ℝ) ≤ 2*k := by
    simp only [← Nat.cast_sum]
    exact_mod_cast (sum_le_sum_of_subset (subset_univ S)).trans hu
  have hm : ∑ i, e i ≤ tau d*(2*k) + L2 d ^ 12 * tol d k := by
    rw [← sum_subset (subset_univ S) he]
    refine le_trans (sum_le_sum (fun i hi ↦ a₀.site i u (mem_filter.mp hi).2)) ?_
    rw [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul]
    have hl : 0 < L3 d := by linarith only [s.three]
    exact add_le_add (mul_le_mul_of_nonneg_left hv b.large.tau.1)
      (mul_le_mul_of_nonneg_right (hc u) (by unfold tol; positivity))
  have hh := h.additional b s hc u
  simp only [sum_sub_distrib] at hh
  unfold e at hm
  have hs := s.vertex_slack
  rw [mul_add,← mul_div_assoc,← mul_assoc, mul_comm _ (16:ℝ)] at hs
  have heq : (1 + 1/log d) * 2 * tau d * k =
      tau d*(2*k) + 2*tau d*k/log d := by ring
  rw [heq]
  linarith only [hh,hm,hs]

end LinearArboricity.Cycles.StageRanks
