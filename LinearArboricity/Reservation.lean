import LinearArboricity.ReservationWeights
import LinearArboricity.Sampling

/-! The matching reservations required before applying Theorem 4.1.
Use the linear upper bound from charged incidences for the trimming loss. -/

open Finset SimpleGraph Real
open scoped Classical

namespace LinearArboricity.Cycles

universe u w

variable {V : Type u} {W : Type w} [Fintype W]
  {G : SimpleGraph V} {H : SimpleGraph W} {A : Finset (Finset V)}
  {q n d : ℕ} {θ : ℝ} {M B : SimpleGraph W} {F : Fin q → SimpleGraph W} {r : Fin q}
  {L : Fin n → SimpleGraph W} {f : V ↪ W}

lemma reserved_count (hm : ∀ x, M.degree x ≤ 1) (f : V ↪ W) (L : Fin n → SimpleGraph W)
    (U : ↥A) (z : Sym2 W → Bool) :
    (∑ e, if z e then (cost f M L (Sum.inl U) e : ℝ) else 0) =
      ((U.val.filter fun x => f x ∈ (keep M fun v => z (key M v) = true).support).card : ℝ) := by
  let R := keep M fun v => z (key M v) = true
  rw [cost_selected]
  have he : (univ.filter fun v => z (key M v) = true ∧ v ∈ eligible f M U) =
      (U.val.filter fun x => f x ∈ R.support).map f := by
    ext v
    simp only [mem_filter, mem_univ, true_and, eligible, mem_map]
    constructor
    · rintro ⟨hz, x, ⟨hx, hm'⟩, rfl⟩
      exact ⟨x, ⟨hx, (support_keep hm z _).mpr ⟨hm', hz⟩⟩, rfl⟩
    · rintro ⟨x, ⟨hx, hr⟩, rfl⟩
      obtain ⟨hm', hz⟩ := (support_keep hm z _).mp hr
      exact ⟨hz, x, ⟨hx, hm'⟩, rfl⟩
  have hh (v : W) : (if z (key M v) then score f M L (Sum.inl U) v else 0) =
      if z (key M v) = true ∧ v ∈ eligible f M U then 1 else 0 := by
    by_cases hz : z (key M v) = true <;> simp [hz, score]
  simp_rw [hh]
  rw [← sum_filter, he, sum_const, smul_eq_mul, mul_one, card_map]

/-- Reserve enough matching edges for each test while keeping a large
sublist for every cycle. -/
theorem Host.reserve (h : Host G A d θ f H F r B M L) (ha : ExteriorFamily A d)
    (ht : 0 < θ) (ht' : θ < 1 / 10) (hd : Sampling.Large θ d) :
    ∃ R M' T, Reserve f A θ M R M' L T := by
  let w := fun (i : Req A n) (e : Sym2 W) => (cost f M L i e : ℝ)
  let upper := fun i : Req A n => Sum.isRight i
  have hw (i : Req A n) (e : Sym2 W) : 0 ≤ w i e ∧ w i e ≤ 4 :=
    ⟨Nat.cast_nonneg _, by unfold w; exact_mod_cast h.cost_bound i e⟩
  have hu (i : Req A n) : ∑ e, w i e ≤ 2 * size L i := by
    unfold w
    rw [← Nat.cast_sum]
    cases i with
    | inl U =>
      rw [cost_left]
      have h1 := Nat.cast_le (α := ℝ) |>.mpr
        (card_filter_le U.val (fun x => f x ∈ M.support))
      change _ ≤ 2 * (U.val.card : ℝ)
      linarith only [h1, Nat.cast_nonneg (α := ℝ) U.val.card]
    | inr j =>
      rw [cost_right, Nat.cast_mul, Nat.cast_ofNat]
      exact le_rfl
  have hl (i : Req A n) (hi : upper i = false) : 9/10 * size L i ≤ ∑ e, w i e := by
    cases i with
    | inl U =>
      unfold w
      rw [← Nat.cast_sum, cost_left]
      exact h.coverage U U.property
    | inr j => exact Bool.noConfusion hi
  have hn (i : Req A n) : log d ^ 201 ≤ size L i := by
    cases i with
    | inl U => exact hd.tests.trans (ha.size U U.property).1
    | inr j => exact h.lists.lower j
  have hpos : 1 ≤ d := by have := hd.degree; omega
  obtain ⟨z, hz⟩ := Sampling.reserve ht ht' hd w (size L) upper hw hu hl hn
    (h.row ha hpos) (h.column ha hpos hd.log_bound ht)
  let T (j : Fin n) := keep (L j) (fun v => z (key M v) = false)
  refine ⟨_, _, T, matching_split h.matching z, matching_disjoint M z, ?_,
    fun j => keep_le _ _, ?_, ?_⟩
  · intro U hU
    rw [← reserved_count h.matching f L (⟨U, hU⟩ : ↥A) z]
    exact hz (Sum.inl ⟨U, hU⟩)
  · intro j x y he hx
    have hz' := (support_keep h.matching z _).mp hx
    exact Bool.noConfusion (hz'.2.symm.trans he.2.1)
  · intro j
    have h1 := hz (Sum.inr j)
    change (∑ e, if z e then (cost f M L (A := A) (Sum.inr j) e : ℝ) else 0) ≤
      θ / 20 * (L j).edgeFinset.card at h1
    rw [cost_selected] at h1
    have h2 := keep_count (L j) (fun x => z (key M x))
    have h3 : ((L j).edgeFinset.card : ℝ) ≤ ((T j).edgeFinset.card : ℝ) +
        ((∑ x, if z (key M x) then (L j).degree x else 0 : ℕ) : ℝ) := by
      exact_mod_cast h2
    change ((∑ x, if z (key M x) then (L j).degree x else 0 : ℕ) : ℝ) ≤ _ at h1
    linarith only [h1, h3]

end LinearArboricity.Cycles
