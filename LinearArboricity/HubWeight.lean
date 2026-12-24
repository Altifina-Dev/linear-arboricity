import LinearArboricity.Moore
import LinearArboricity.WaitingVariance

/-! Hubs of small total weight cannot concentrate almost all of their
tags on a small set. A pointwise square bound suffices in place of
taking square roots. -/

open Finset SimpleGraph Real
open scoped Classical

namespace LinearArboricity.Separation
open Body

universe u

variable {V : Type u} [Fintype V] {G H : SimpleGraph V} {U X : Finset V}
    {A : Finset (SimpleGraph V)} {d k n : ℕ}

theorem twice_local (G : SimpleGraph V) (U : Finset V) :
    2 * (∑ x ∈ U, G.degree x) ≤ (∑ x, G.degree x) + U.card^2 := by
  let W := (univ : Finset V) \ U
  have he (x : V) : G.degree x = degIn G U x + degIn G W x := by
    have hh := degIn_add_out G U x
    have hs : G.neighborFinset x ∩ W = G.neighborFinset x \ U := by
      ext; simp [W]
    rw [← hh]
    exact congrArg (_ + ·) (congrArg Finset.card hs.symm)
  have hc : ∑ x ∈ U, degIn G U x ≤ U.card^2 := by
    refine (sum_le_sum (fun x _ => degIn_le_card G U x)).trans_eq ?_
    rw [sum_const,smul_eq_mul,sq]
  have hb : ∑ x ∈ W, degIn G U x ≤ ∑ x ∈ W, G.degree x :=
    sum_le_sum (fun x _ => card_le_card inter_subset_left)
  have hh : ∑ x ∈ U, G.degree x = (∑ x ∈ U, degIn G U x) + ∑ x ∈ W, degIn G U x := by
    rw [sum_congr rfl (fun x (_ : x ∈ U) => he x),sum_add_distrib,degIn_exchange G U W]
  rw [← sum_sdiff (subset_univ U)]
  unfold W at *
  omega

theorem mass_local (h : Family G d A) (hd : 2 ≤ (d : ℝ)) (U : Finset V) :
    2 * (∑ x ∈ U, mass d A x) ≤ total d A + (U.card : ℝ)^2 / (d-1 : ℝ) := by
  have hh : 2 * (∑ x ∈ U, ((aggregate A).degree x : ℝ)) ≤
      (∑ x, ((aggregate A).degree x : ℝ)) + (U.card : ℝ)^2 := by
    exact_mod_cast twice_local (aggregate A) U
  rw [← mass_total]
  simp_rw [h.mass_eq]
  unfold share
  rw [← Body.sum_div,← Body.sum_div,← mul_div_assoc,← add_div]
  exact div_le_div_of_nonneg_right hh (by linarith)

theorem spread_mass (h : Family G d A) (hd : 10 ≤ (d : ℝ))
    (hw : total d A < (d : ℝ)/100) (hu : (U.card : ℝ) ≤ 5 * total d A) :
    ∑ x ∈ U, mass d A x ≤ 7/10 * total d A := by
  have hh := mass_local h (by linarith) U
  have hc : (U.card : ℝ) ≤ ((d : ℝ)-1) * (2/25) := by linarith
  have hb : (U.card : ℝ)^2 / ((d : ℝ)-1) ≤ 2/5 * total d A := by
    rw [div_le_iff₀ (by linarith : 0 < (d : ℝ)-1)]
    linarith only [mul_le_mul hc hu (Nat.cast_nonneg _)
      (by linarith : 0 ≤ ((d : ℝ)-1)*(2/25))]
  linarith

theorem hub_weight (h : Family G d A) (hd : 10 ≤ (d : ℝ)) (hu : U.Nonempty)
    (hs : (U.card : ℝ) ≤ 5 * total d A) (p : V → ℝ)
    (hc : 19/20 * total d A ≤ ∑ v ∈ U, p v)
    (he : ∑ v, (p v - mass d A v)^2 ≤ total d A / 400) :
    (d : ℝ)/100 ≤ total d A := by
  by_contra! hn
  have ha := spread_mass h hd hn hs
  have hb : ∑ v ∈ U, (p v - mass d A v)^2 ≤ total d A / 400 :=
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)).trans he
  have hh (v : V) : p v ≤ mass d A v + 10 * (p v - mass d A v)^2 + 1/40 := by
    linarith only [sq_nonneg (p v - mass d A v - 1/20)]
  have hw := sum_le_sum (s := U) (fun v _ => hh v)
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul] at hw
  have hp : (0 : ℝ) < U.card := by exact_mod_cast card_pos.mpr hu
  linarith only [ha,hb,hc,hs,hw,hp]

end LinearArboricity.Separation
