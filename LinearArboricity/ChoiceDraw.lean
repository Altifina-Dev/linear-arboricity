import LinearArboricity.ChoiceRank
import LinearArboricity.ReservationWeights
import LinearArboricity.Sampling

/-!
# Sampling path components for §6.1

Sample both ends of a matching edge together, using its key from §4.
The lower bound counts incidences towards a prescribed set X. A second
application with the first sample as X will count spare edges.
-/

open scoped Classical
open Finset SimpleGraph Real

namespace LinearArboricity.Cycles

universe u

variable {V : Type u} [Fintype V] {n b : ℕ} {α τ : ℝ} {M : SimpleGraph V}
    {L : Fin n → SimpleGraph V}

theorem degIn_full (G : SimpleGraph V) (x : V) :
    degIn G univ x = G.degree x := by simp [degIn]

private noncomputable def points (G M : SimpleGraph V) (X : Finset V) (e : Sym2 V) : ℕ :=
  ∑ x ∈ univ.filter (fun x ↦ key M x = e), degIn G X x

private theorem points_sum (G M : SimpleGraph V) (X : Finset V) :
    ∑ e, points G M X e = ∑ x ∈ X, G.degree x := by
  rw [show ∑ e, points G M X e = ∑ x, degIn G X x from
    sum_fiberwise univ (key M) (degIn G X), degIn_exchange]
  exact sum_congr rfl fun x _ ↦ degIn_full _ _

private theorem points_draw (G M : SimpleGraph V) (X : Finset V) (z : Sym2 V → Bool) :
    (∑ e, if z e then (points G M X e : ℝ) else 0) =
      ((∑ x ∈ univ.filter (fun x ↦ z (key M x)), degIn G X x : ℕ) : ℝ) := by
  rw [sum_filter, ← sum_fiberwise univ (key M)
    (fun x ↦ if z (key M x) then degIn G X x else 0), Nat.cast_sum]
  refine sum_congr rfl fun e _ ↦ ?_
  cases he : z e
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rw [sum_eq_zero (fun x hx ↦ by rw [(mem_filter.mp hx).2, he]; rfl), Nat.cast_zero]
  · simp only [↓reduceIte]
    exact congrArg (fun n : ℕ ↦ (n : ℝ)) (sum_congr rfl fun x hx ↦ by
      rw [(mem_filter.mp hx).2, he]; rfl)

private theorem Lists.points_bound (l : Lists M L b α) (j : Fin n)
    (X : Finset V) (e : Sym2 V) : points (L j) M X e ≤ 4 := by
  have hd x : degIn (L j) X x ≤ 2 :=
    (card_le_card inter_subset_left).trans (l.atMostTwo j x)
  refine le_trans (sum_le_sum (fun x _ ↦ hd x)) ?_
  rw [sum_const, smul_eq_mul]
  have h := fiber_size M e
  omega

private theorem Lists.points_column (l : Lists M L b α)
    (X : Fin n × Bool → Finset V) (e : Sym2 V) :
    (univ.filter fun i : Fin n × Bool ↦ (points (L i.1) M (X i) e : ℝ) ≠ 0).card ≤ 4 * b^2 := by
  have hd x : (∑ i : Fin n × Bool, degIn (L i.1) (X i) x) ≤ 2 * b^2 := by
    refine le_trans (sum_le_sum (g := fun i ↦ (L i.1).degree x)
      (fun _ _ ↦ card_le_card inter_subset_left)) ?_
    rw [Fintype.sum_prod_type]
    simpa [← mul_sum] using Nat.mul_le_mul_left 2 (l.total x)
  refine (support_count _).trans ?_
  unfold points
  rw [sum_comm]
  refine le_trans (sum_le_sum fun x _ ↦ hd x) ?_
  rw [sum_const, smul_eq_mul]
  have h := Nat.mul_le_mul_right (2 * b^2) (fiber_size M e)
  omega

theorem Lists.sample (l : Lists M L b α) (ht : 0 < τ) (ht' : τ < 1 / 10)
    (hd : 32 ≤ b) (X : Finset V)
    (htail : ∀ j, 8 * log b ≤ τ ^ 2 * ((∑ x ∈ X, (L j).degree x : ℕ) : ℝ) / 1000000) :
    ∃ Z : Finset V, (∀ x ∈ Z, ∀ y, M.Adj x y → y ∈ Z) ∧
      (∀ j, ((∑ x ∈ Z, (L j).degree x : ℕ) : ℝ) ≤ τ / 10 * (L j).edgeFinset.card) ∧
      ∀ j, τ / 200 * ((∑ x ∈ X, (L j).degree x : ℕ) : ℝ) ≤
        ((∑ x ∈ Z, degIn (L j) X x : ℕ) : ℝ) := by
  let I := Fin n × Bool
  let Y (i : I) := if i.2 then (univ : Finset V) else X
  let w (i : I) (e : Sym2 V) := points (L i.1) M (Y i) e
  let N (i : I) := ∑ x ∈ Y i, (L i.1).degree x
  have he (i) : ∑ e, (w i e : ℝ) = N i := by
    exact_mod_cast points_sum (L i.1) M (Y i)
  have hc : b^2 ≤ b^3 := Nat.pow_le_pow_right (by omega) (by decide)
  have hr (i : I) : (univ.filter fun e ↦ (w i e : ℝ) ≠ 0).card ≤ 2 * b^3 := by
    refine (support_count (w i)).trans ?_
    unfold w
    rw [points_sum]
    exact (sum_le_sum_of_subset (subset_univ _)).trans
      ((L i.1).sum_degrees_eq_twice_card_edges.le.trans
        (Nat.mul_le_mul_left 2 ((l.upper _).trans hc)))
  have hb (i : I) : 8 * log b ≤ τ^2 * N i / 1000000 := by
    have hs : X ⊆ Y i := by unfold Y; split <;> simp
    have hn : ((∑ x ∈ X, (L i.1).degree x : ℕ) : ℝ) ≤ N i :=
      Nat.cast_le.mpr (sum_le_sum_of_subset hs)
    exact (htail _).trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hn (sq_nonneg _)) (by norm_num))
  obtain ⟨z, hz⟩ := Sampling.reserve_low ht ht' hd (fun i e ↦ (w i e : ℝ))
    (fun i ↦ (N i : ℝ)) Prod.snd
    (fun i e ↦ ⟨Nat.cast_nonneg _, by dsimp only [w]; exact_mod_cast l.points_bound i.1 (Y i) e⟩)
    (fun i ↦ by rw [he]; linarith [Nat.cast_nonneg (α := ℝ) (N i)])
    (fun i _ ↦ by rw [he]; linarith [Nat.cast_nonneg (α := ℝ) (N i)])
    (fun _ ↦ Nat.cast_nonneg _) hb hr
    (fun e ↦ (l.points_column Y e).trans (Nat.mul_le_mul_left _ hc))
  refine ⟨univ.filter fun x ↦ z (key M x), ?_, ?_, ?_⟩
  · intro x hx y hxy
    exact mem_filter.mpr ⟨mem_univ _, key_agree l.matching hxy ▸ (mem_filter.mp hx).2⟩
  · intro j
    have h := hz (j, true)
    simp only [w, N, Y, ↓reduceIte, points_draw, degIn_full,
      sum_degrees_eq_twice_card_edges, Nat.cast_mul, Nat.cast_ofNat] at h
    linarith only [h]
  · intro j
    simpa only [w, N, Y, Bool.false_eq_true, ↓reduceIte, points_draw] using hz (j, false)

end LinearArboricity.Cycles
