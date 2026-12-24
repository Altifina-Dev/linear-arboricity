import LinearArboricity.DenseFourth

/-! Unary tests and tests of pairs under independent permutations. -/

open scoped Classical
open Finset

namespace LinearArboricity.Dense.Template

variable {α β σ Ω : Type*} [Fintype Ω] {b m ε : ℝ} {f : Ω → ℝ}

lemma Fourth.bound (h : ∀ ω, f ω ≤ b) : Fourth f b m := by
  have he (ω) : excess f b ω = 0 := max_eq_right (sub_nonpos.mpr (h ω))
  unfold Fourth
  simp only [he, zero_pow (by decide : 4 ≠ 0), sum_const_zero]
  positivity

lemma Fourth.choose [Nonempty Ω] [Fintype β] {F : β → Ω → ℝ} {B : β → ℝ}
    (h : ∀ i, Fourth (F i) (B i) m)
    (hp : 0 ≤ ε) (hs : (Fintype.card β : ℝ) * (256 * m ^ 2) < ε ^ 4) :
    ∃ ω, ∀ i, F i ω ≤ B i + ε := by
  by_contra! hbad
  have hω (ω) : ε ^ 4 ≤ ∑ i, (excess (F i) (B i) ω)^4 := by
    obtain ⟨i, hi⟩ := hbad ω
    have hh : ε ≤ excess (F i) (B i) ω := le_max_of_le_left (by linarith only [hi])
    exact (pow_le_pow_left₀ hp hh 4).trans
      (single_le_sum (f := fun i => (excess (F i) (B i) ω)^4)
        (fun i _ => by positivity) (mem_univ i))
  have hl := sum_le_sum (s := univ) (fun ω _ => hω ω)
  rw [sum_comm (s := univ) (t := univ), sum_const, card_univ, nsmul_eq_mul] at hl
  have hu := hl.trans (sum_le_sum (fun i _ => show _ ≤ _ from h i))
  rw [sum_const, card_univ, nsmul_eq_mul] at hu
  linarith only [hu, mul_lt_mul_of_pos_left hs (by positivity : 0 < (Fintype.card Ω : ℝ))]

abbrev Draw (σ α : Type*) := σ → Equiv.Perm α

noncomputable def exchange (s : σ) (i j : α) : Equiv.Perm (Draw σ α) where
  toFun ω := fun t => if t = s then (Equiv.swap i j).trans (ω t) else ω t
  invFun ω := fun t => if t = s then (Equiv.swap i j).trans (ω t) else ω t
  left_inv := by
    intro ω
    funext t
    ext x
    by_cases h : t = s <;> simp [h]
  right_inv := by
    intro ω
    funext t
    ext x
    by_cases h : t = s <;> simp [h]

@[simp] lemma exchange_same (s : σ) (i j x : α) (ω : Draw σ α) :
    exchange s i j ω s x = ω s (Equiv.swap i j x) := by simp [exchange]

lemma exchange_other {s t : σ} (h : t ≠ s) (i j : α) (ω : Draw σ α) :
    exchange s i j ω t = ω t := by simp [exchange, h]

variable {A : Finset β} {x y : β → α}

private lemma touched (i j : α) (hx : Set.InjOn x A) :
    (A.filter fun a => x a = i ∨ x a = j).card ≤ 2 := by
  refine le_trans (card_le_card_of_injOn x (t := {i, j}) ?_ ?_) card_le_two
  · intro a ha
    simpa using (mem_filter.mp ha).2
  · exact hx.mono (filter_subset _ _)

private lemma lipschitz (s : σ) (R : Draw σ α → β → Prop)
    (hx : Set.InjOn x A) (hy : Set.InjOn y A)
    (h : ∀ ω i j a, a ∈ A → x a ≠ i → x a ≠ j → y a ≠ i → y a ≠ j →
      R (exchange s i j ω) a → R ω a) (ω : Draw σ α) (i j : α) :
    hits A R (exchange s i j ω) ≤ hits A R ω + 4 := by
  let X := A.filter fun a => x a = i ∨ x a = j
  let Y := A.filter fun a => y a = i ∨ y a = j
  have hs : A.filter (R (exchange s i j ω)) ⊆ (A.filter (R ω)) ∪ (X ∪ Y) := by
    intro a ha
    obtain ⟨ha, he⟩ := mem_filter.mp ha
    rw [mem_union, mem_union]
    by_cases hx : x a = i ∨ x a = j
    · exact .inr (.inl (mem_filter.mpr ⟨ha, hx⟩))
    by_cases hy : y a = i ∨ y a = j
    · exact .inr (.inr (mem_filter.mpr ⟨ha, hy⟩))
    exact .inl (mem_filter.mpr ⟨ha, h ω i j a ha (not_or.mp hx).1 (not_or.mp hx).2
      (not_or.mp hy).1 (not_or.mp hy).2 he⟩)
  have hc : (X ∪ Y).card ≤ 4 :=
    (card_union_le _ _).trans (Nat.add_le_add (touched i j hx) (touched i j hy))
  unfold hits
  exact_mod_cast (card_le_card hs).trans ((card_union_le _ _).trans (Nat.add_le_add_left hc _))

variable [Fintype (Draw σ α)] [Fintype α] [Nonempty α] {D : ℝ}

theorem unary (s : σ) (R : Draw σ α → β → α → Prop) (hx : Set.InjOn x A)
    (hf : ∀ ω i j a z, R (exchange s i j ω) a z = R ω a z)
    (hs : ∀ ω a, a ∈ A → ((univ.filter (R ω a)).card : ℝ) ≤ D)
    (hb : A.card * D ≤ (Fintype.card α : ℝ) * b)
    (h1 : b ≤ Fintype.card α) :
    Fourth (hits A (fun ω a => R ω a (ω s (x a)))) b (Fintype.card α) := by
  apply fourth_of_exchange (fun a j => exchange s (x a) j) _ hb h1
  · intro ω a _ j
    refine lipschitz s (fun ω a => R ω a (ω s (x a))) hx hx ?_ ω (x a) j
    intro ω i j a _ hi hj _ _
    simp only [exchange_same, Equiv.swap_apply_of_ne_of_ne hi hj, hf, imp_self]
  · intro ω a ha
    refine le_trans ?_ (hs ω a ha)
    norm_cast
    refine card_le_card_of_injOn (ω s) ?_ (ω s).injective.injOn
    intro j hj
    exact mem_filter.mpr ⟨mem_univ _, by simpa only [exchange_same, Equiv.swap_apply_left, hf]
      using (mem_filter.mp hj).2⟩

theorem binary (s : σ) (R : β → α → α → Prop) (hx : Set.InjOn x A)
    (hy : Set.InjOn y A) (hne : ∀ a ∈ A, y a ≠ x a)
    (hs : ∀ a, a ∈ A → ∀ w, ((univ.filter fun z => R a z w).card : ℝ) ≤ D)
    (hb : A.card * (D + 1) ≤ (Fintype.card α : ℝ) * b)
    (h1 : b ≤ Fintype.card α) :
    Fourth (hits A (fun (ω : Draw σ α) a => R a (ω s (x a)) (ω s (y a))))
      b (Fintype.card α) := by
  apply fourth_of_exchange (fun a j => exchange s (x a) j) _ hb h1
  · intro ω a _ j
    refine lipschitz s (fun ω a => R a (ω s (x a)) (ω s (y a))) hx hy ?_ ω (x a) j
    intro ω i j a _ hi hj hi' hj'
    simp only [exchange_same, Equiv.swap_apply_of_ne_of_ne hi hj,
      Equiv.swap_apply_of_ne_of_ne hi' hj', imp_self]
  · intro ω a ha
    let B := univ.filter fun z => R a z (ω s (y a))
    have hh : ((insert (ω s (y a)) B).card : ℝ) ≤ D + 1 := by
      exact le_trans (by exact_mod_cast card_insert_le (ω s (y a)) B :
        ((insert (ω s (y a)) B).card : ℝ) ≤ B.card + 1)
        (add_le_add (hs a ha _) le_rfl)
    refine le_trans ?_ hh
    norm_cast
    refine card_le_card_of_injOn (ω s) ?_ (ω s).injective.injOn
    intro j hj
    by_cases h : y a = j
    · exact mem_insert.mpr (.inl (congrArg _ h.symm))
    exact mem_insert.mpr (.inr (mem_filter.mpr ⟨mem_univ _, by
      simpa only [exchange_same, Equiv.swap_apply_left,
        Equiv.swap_apply_of_ne_of_ne (hne a ha) h] using (mem_filter.mp hj).2⟩))

end LinearArboricity.Dense.Template
