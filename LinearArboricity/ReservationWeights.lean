import LinearArboricity.ReservationGraph

/-! Encode each coverage and trimming requirement as a weighted sum of bits
of matching edges. The row and column estimates count possible dependencies. -/

open Finset SimpleGraph Real
open scoped Classical

namespace LinearArboricity.Cycles

universe u w

variable {V : Type u} {W : Type w} [Fintype W]
  {G : SimpleGraph V} {H : SimpleGraph W} {A : Finset (Finset V)}
  {q n d : ℕ} {θ : ℝ} {M B : SimpleGraph W} {F : Fin q → SimpleGraph W} {r : Fin q}
  {L : Fin n → SimpleGraph W} {f : V ↪ W}

abbrev Req (A : Finset (Finset V)) (n : ℕ) := Sum (↥A) (Fin n)

noncomputable def eligible (f : V ↪ W) (M : SimpleGraph W) (U : Finset V) :=
  (U.filter fun x => f x ∈ M.support).map f

noncomputable def score (f : V ↪ W) (M : SimpleGraph W) (L : Fin n → SimpleGraph W)
    (i : Req A n) (x : W) : ℕ :=
  match i with
  | .inl U => if x ∈ eligible f M U then 1 else 0
  | .inr j => (L j).degree x

noncomputable def size (L : Fin n → SimpleGraph W) (i : Req A n) : ℝ :=
  match i with
  | .inl U => U.val.card
  | .inr j => (L j).edgeFinset.card

noncomputable def cost (f : V ↪ W) (M : SimpleGraph W) (L : Fin n → SimpleGraph W)
    (i : Req A n) (e : Sym2 W) : ℕ :=
  ∑ x ∈ univ.filter (fun x => key M x = e), score f M L i x

lemma cost_sum (f : V ↪ W) (M : SimpleGraph W) (L : Fin n → SimpleGraph W) (i : Req A n) :
    ∑ e, cost f M L i e = ∑ x, score f M L i x :=
  sum_fiberwise univ (key M) (score f M L i)

lemma cost_selected (f : V ↪ W) (M : SimpleGraph W) (L : Fin n → SimpleGraph W)
    (i : Req A n) (z : Sym2 W → Bool) :
    (∑ e, if z e then (cost f M L i e : ℝ) else 0) =
      ((∑ x, if z (key M x) then score f M L i x else 0 : ℕ) : ℝ) := by
  rw [← sum_fiberwise univ (key M) (fun x => if z (key M x) then score f M L i x else 0),
    Nat.cast_sum]
  apply sum_congr rfl
  intro e _
  cases he : z e
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rw [sum_eq_zero (fun x hx => by rw [(mem_filter.mp hx).2, he]; rfl), Nat.cast_zero]
  · simp only [↓reduceIte]
    exact congrArg (fun n : ℕ => (n : ℝ)) (sum_congr rfl fun x hx => by
      rw [(mem_filter.mp hx).2, he]; rfl)

lemma cost_left (f : V ↪ W) (M : SimpleGraph W) (L : Fin n → SimpleGraph W) (U : ↥A) :
    ∑ e, cost f M L (Sum.inl U) e = (U.val.filter fun x => f x ∈ M.support).card := by
  rw [cost_sum]
  change (∑ x, if x ∈ eligible f M U then 1 else 0 : ℕ) = _
  rw [← sum_filter, sum_const, smul_eq_mul, mul_one]
  have he : (univ.filter fun x => x ∈ eligible f M U) = eligible f M U := by ext; simp
  rw [he, eligible, card_map]

lemma cost_right (f : V ↪ W) (M : SimpleGraph W) (L : Fin n → SimpleGraph W) (j : Fin n) :
    ∑ e, cost f M L (A := A) (Sum.inr j) e = 2 * (L j).edgeFinset.card := by
  rw [cost_sum]
  exact (L j).sum_degrees_eq_twice_card_edges

lemma eligible_overlap (hA : ExteriorFamily A d) (f : V ↪ W) (M : SimpleGraph W)
    (x : W) : (∑ U : ↥A, if x ∈ eligible f M U then 1 else 0 : ℕ) ≤ d ^ 3 := by
  rw [← sum_filter, sum_const, smul_eq_mul, mul_one]
  by_cases hn : ∃ v, f v = x
  · obtain ⟨v, rfl⟩ := hn
    refine le_trans ?_ (hA.overlap v)
    refine card_le_card_of_injOn Subtype.val ?_ (fun _ _ _ _ he => Subtype.ext he)
    intro U hu
    obtain ⟨w, hw, he⟩ := mem_map.mp (mem_filter.mp hu).2
    obtain rfl := f.injective he
    exact mem_filter.mpr ⟨U.property, (mem_filter.mp hw).1⟩
  · have he : ∀ U : ↥A, x ∉ eligible f M U := fun _ h => by
      obtain ⟨v, _, hv⟩ := mem_map.mp h
      exact hn ⟨v, hv⟩
    simp [he]

lemma Host.cost_bound (h : Host G A d θ f H F r B M L) (i : Req A n) (e : Sym2 W) :
    cost f M L i e ≤ 4 := by
  have hb (x : W) : score f M L i x ≤ 2 := by
    cases i with
    | inl U => simp [score]; split <;> omega
    | inr j => exact h.lists.atMostTwo j x
  refine le_trans (sum_le_sum (fun x _ => hb x)) ?_
  rw [sum_const, smul_eq_mul]
  have h1 := fiber_size M e
  omega

lemma support_count {I : Type*} [Fintype I] (w : I → ℕ) :
    (univ.filter fun i => (w i : ℝ) ≠ 0).card ≤ ∑ i, w i := by
  let T := univ.filter fun i => (w i : ℝ) ≠ 0
  calc
    _ = ∑ _i ∈ T, 1 := by simp [T]
    _ ≤ ∑ i ∈ T, w i := sum_le_sum fun i hi => Nat.pos_of_ne_zero
      (fun he => (mem_filter.mp hi).2 (by rw [he, Nat.cast_zero]))
    _ ≤ _ := sum_le_sum_of_subset (subset_univ _)

lemma Host.column (h : Host G A d θ f H F r B M L) (hA : ExteriorFamily A d)
    (hd : 1 ≤ d) (hd' : 2 ≤ log d) (ht : 0 < θ) (e : Sym2 W) :
    (univ.filter fun i : Req A n => (cost f M L i e : ℝ) ≠ 0).card ≤ 4 * d ^ 3 := by
  have h3 : d ^ 2 ≤ d ^ 3 := Nat.pow_le_pow_right hd (by decide)
  have he (x : W) : (∑ i : Req A n, score f M L i x) ≤ 2 * d ^ 3 := by
    rw [Fintype.sum_sum_type]
    exact (Nat.add_le_add (eligible_overlap hA f M x) ((h.lists.total hd' ht x).trans h3)).trans
      (by rw [two_mul])
  refine (support_count _).trans ?_
  unfold cost
  rw [sum_comm]
  refine le_trans (sum_le_sum (fun x _ => he x)) ?_
  rw [sum_const, smul_eq_mul]
  have hh := Nat.mul_le_mul_right (2 * d ^ 3) (fiber_size M e)
  omega

lemma Host.row (h : Host G A d θ f H F r B M L) (hA : ExteriorFamily A d)
    (hd : 1 ≤ d) (i : Req A n) :
    (univ.filter fun e => (cost f M L i e : ℝ) ≠ 0).card ≤ 2 * d ^ 3 := by
  refine (support_count _).trans ?_
  cases i with
  | inl U =>
    rw [cost_left]
    exact ((card_filter_le _ _).trans (hA.size _ U.property).2).trans (by omega)
  | inr j =>
    rw [cost_right]
    exact Nat.mul_le_mul_left _ ((h.lists.upper j).trans (Nat.pow_le_pow_right hd (by decide)))

end LinearArboricity.Cycles
