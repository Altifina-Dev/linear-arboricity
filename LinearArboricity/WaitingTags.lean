import LinearArboricity.Waiting
import LinearArboricity.WaitingTransferRound

/-! Blocked weight in the two sides together and the blocked tag bound
for coarse groups. -/

open Finset SimpleGraph Real
open scoped Classical

namespace LinearArboricity.Waiting
open Body Scale Stage

universe u

variable {V : Type u} [Fintype V] {J G : SimpleGraph V} {d r k : ℕ}
    {X Y : Finset V} {ks : List ℕ} {m : Fin ks.length → V → ℕ}
    {b : V → ℕ} {a : ℝ}

def Light (J : SimpleGraph V) (X : Finset V) (a : ℝ) :=
  ∀ v, (degIn J X v : ℝ) ≤ a * J.degree v

lemma Light.shares (h : Light J X a) (hd : Ready d) :
    ∑ v ∈ X, share d J v ≤ a * weight d J := by
  have he : ∑ v ∈ X, J.degree v = ∑ v, degIn J X v := by
    simpa [degIn] using degIn_exchange J X univ
  unfold weight share
  rw [← Body.sum_div, ← Body.sum_div, ← mul_div_assoc, ← Nat.cast_sum, he,
    Nat.cast_sum, mul_sum]
  exact div_le_div_of_nonneg_right (sum_le_sum (fun v _ => h v)) hd.denom.le

lemma min_cost (hd : Pool.Large d) (hk : Stage.minimum d ≤ k) :
    8 * L2 d ^ 12 ≤ (k : ℝ) := by
  have hl := hd.regular.one
  have h8 : 8 ≤ L2 d := by linarith only [hd.regular.scale]
  have hh : 8 * L2 d ^ 12 ≤ L2 d ^ 13 := by
    rw [show 13 = 12 + 1 by rfl, pow_succ, mul_comm 8]
    exact mul_le_mul_of_nonneg_left h8 (pow_nonneg hd.regular.pos.le 12)
  refine hh.trans ((pow_le_pow_right₀ hl (show 13 ≤ 5000 by decide)).trans ?_)
  have hf : L4 d ≤ L4 d ^ 10 := by
    simpa using pow_le_pow_right₀ hd.one (show 1 ≤ 10 by decide)
  exact hd.separate.trans (hf.trans ((minimum_bound d).trans (Nat.cast_le.mpr hk)))

lemma Balanced.upper (t : Balanced J d k b) (hd : Pool.Large d)
    (e : Expander J d) (hk : Stage.minimum d ≤ k) (hb : ∀ v, b v ≤ J.degree v)
    (v : V) : (b v : ℝ) ≤ 3 * k * share d J v := by
  by_cases hv : v ∈ verts J
  · have hh : 8 ≤ (k : ℝ) * (1 / L2 d ^ 12) := by
      rw [← mul_div_assoc, mul_one, le_div_iff₀ (pow_pos hd.regular.pos _)]
      exact min_cost hd hk
    have hu := hh.trans (mul_le_mul_of_nonneg_left (e.share_le hd.regular hv) (Nat.cast_nonneg _))
    linarith only [hu, (abs_le.mp (t.close v)).2]
  · have he := degree_out hv
    have h0 := Nat.eq_zero_of_le_zero ((hb v).trans he.le)
    simp [h0, share, he]

lemma Balanced.blocked (t : Balanced J d k b) (hd : Pool.Large d)
    (e : Expander J d) (hk : Stage.minimum d ≤ k) (hb : ∀ v, b v ≤ J.degree v)
    (h : Light J X a) :
    (∑ v ∈ X, (b v : ℝ)) ≤ 3 * a * k * weight d J := by
  have hh := sum_le_sum (s := X) fun v _ => t.upper hd e hk hb v
  rw [← mul_sum] at hh
  linarith only [hh, mul_le_mul_of_nonneg_left (h.shares hd.regular)
    (by positivity : 0 ≤ 3 * (k : ℝ))]

lemma Tagged.blocked (t : Tagged J d r ks m b) (hd : Pool.Large d)
    (e : Expander J d) (hr : Stage.minimum d ≤ r)
    (hk : ∀ i, Stage.minimum d ≤ ks.get i) (h : Light J X a) :
    (∑ v ∈ X, (b v : ℝ)) ≤ 3 * a * r * weight d J ∧
    ∀ i, (∑ v ∈ X, (m i v : ℝ)) ≤ 3 * a * ks.get i * weight d J := by
  refine ⟨t.rest.blocked hd e hr (fun v => (t.cover v).symm ▸ Nat.le_add_right _ _) h,
    fun i => (t.stages i).blocked hd e (hk i) ?_ h⟩
  intro v
  rw [t.cover]
  exact (single_le_sum (f := fun j => m j v) (fun _ _ => Nat.zero_le _)
    (mem_univ i)).trans (Nat.le_add_left _ _)

end LinearArboricity.Waiting
