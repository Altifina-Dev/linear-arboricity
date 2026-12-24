import LinearArboricity.DensePrepared

/-! A counting proof of the simultaneous concentration needed for labeling
in v44 §5.2. For each tested entry we can exchange one label with a free
label. Few exchanges make the test positive, and each exchange changes the
total by at most four. The fourth moment suffices for linearly many tests. -/

open scoped Classical
open Finset

namespace LinearArboricity.Dense.Template

variable {Ω α β : Type*} [Fintype Ω] [Fintype α] [Nonempty α]
  {A : Finset β} {R : Ω → β → Prop} {b D : ℝ}

noncomputable def hits (A : Finset β) (R : Ω → β → Prop) (ω : Ω) : ℝ :=
  (A.filter (R ω)).card

noncomputable def excess (f : Ω → ℝ) (b : ℝ) (ω : Ω) : ℝ :=
  max (f ω - b) 0

def Fourth (f : Ω → ℝ) (b m : ℝ) : Prop :=
  ∑ ω, (excess f b ω) ^ 4 ≤ (Fintype.card Ω : ℝ) * (256 * m ^ 2)

omit [Fintype Ω] in
private lemma hits_sum (A : Finset β) (R : Ω → β → Prop) (g : Ω → ℝ) (ω : Ω) :
    hits A R ω * g ω = ∑ a ∈ A, if R ω a then g ω else 0 := by
  rw [← sum_filter]
  simp [hits]

private lemma shift_weight
    (e : β → α → Equiv.Perm Ω)
    (hs : ∀ ω a, a ∈ A → ((univ.filter fun j => R (e a j ω) a).card : ℝ) ≤ D)
    (hb : A.card * D ≤ (Fintype.card α : ℝ) * b)
    (g d : Ω → ℝ) (hn : ∀ ω, 0 ≤ g ω + d ω)
    (hc : ∀ ω a, a ∈ A → ∀ j, g (e a j ω) ≤ g ω + d ω) :
    ∑ ω, (hits A R ω - b) * g ω ≤ b * ∑ ω, d ω := by
  have ha (a : β) (ha : a ∈ A) :
      (Fintype.card α : ℝ) * ∑ ω, (if R ω a then g ω else 0) ≤
        D * ∑ ω, (g ω + d ω) := by
    calc
      _ = ∑ j : α, ∑ ω, if R (e a j ω) a then g (e a j ω) else 0 := by
        have h (j : α) := Equiv.sum_comp (e a j) (fun ω => if R ω a then g ω else 0)
        simp only [h, sum_const, card_univ, nsmul_eq_mul]
      _ ≤ _ := by
        rw [sum_comm, mul_sum]
        refine sum_le_sum fun ω _ => ?_
        change ∑ j, (if R (e a j ω) a then g (e a j ω) else 0) ≤ _
        rw [← sum_filter]
        refine (sum_le_sum (fun j _ => hc ω a ha j)).trans ?_
        rw [sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (hs ω a ha) (hn ω)
  have hm : (Fintype.card α : ℝ) * (∑ ω, hits A R ω * g ω) ≤
      (Fintype.card α : ℝ) * b * ∑ ω, (g ω + d ω) := by
    simp_rw [hits_sum A R g]
    rw [sum_comm, mul_sum]
    refine (sum_le_sum ha).trans ?_
    rw [sum_const, nsmul_eq_mul, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hb (sum_nonneg fun ω _ => hn ω)
  rw [mul_assoc, mul_le_mul_iff_right₀ (by positivity : 0 < (Fintype.card α : ℝ)),
    sum_add_distrib, mul_add] at hm
  simp_rw [sub_mul, sum_sub_distrib, ← mul_sum]
  exact sub_le_iff_le_add'.mpr hm

theorem fourth_of_exchange
    (e : β → α → Equiv.Perm Ω)
    (hs : ∀ ω a, a ∈ A → ((univ.filter fun j => R (e a j ω) a).card : ℝ) ≤ D)
    (hb : A.card * D ≤ (Fintype.card α : ℝ) * b)
    (h1 : b ≤ Fintype.card α)
    (hc : ∀ ω a, a ∈ A → ∀ j, hits A R (e a j ω) ≤ hits A R ω + 4) :
    Fourth (hits A R) b (Fintype.card α) := by
  let t := excess (hits A R) b
  have hn (ω) : 0 ≤ t ω := le_max_right _ _
  have ht (ω a) (ha : a ∈ A) (j) : t (e a j ω) ≤ t ω + 4 := by
    refine max_le ?_ (by linarith only [hn ω])
    have he : hits A R ω - b ≤ t ω := le_max_left _ _
    linarith only [he, hc ω a ha j]
  have h2 : (∑ ω, (t ω)^2) ≤ b * ((Fintype.card Ω : ℝ) * 4) := by
    have hh := shift_weight e hs hb t (fun _ => 4) (fun ω => by linarith only [hn ω]) ht
    simpa only [sum_const, card_univ, nsmul_eq_mul] using
      (calc
        (∑ ω, (t ω)^2) = ∑ ω, (hits A R ω - b) * t ω := by
          refine sum_congr rfl fun ω _ => ?_
          unfold t excess
          rcases le_total (hits A R ω - b) 0 with h | h
          · simp [max_eq_right h]
          · rw [max_eq_left h, sq]
        _ ≤ _ := hh)
  have hc' (ω a) (ha : a ∈ A) (j) :
      t (e a j ω) ^ 3 ≤ t ω ^ 3 + (36 * t ω ^ 2 + 88) := by
    refine (pow_le_pow_left₀ (hn _) (ht ω a ha j) 3).trans ?_
    nlinarith only [sq_nonneg (t ω - 1)]
  have hh := shift_weight e hs hb (fun ω => t ω ^ 3)
    (fun ω => 36 * t ω ^ 2 + 88) (fun ω => by have := hn ω; positivity) hc'
  have hm : 1 ≤ (Fintype.card α : ℝ) := by exact_mod_cast Fintype.card_pos
  calc
    _ = ∑ ω, (hits A R ω - b) * t ω ^ 3 := by
      refine sum_congr rfl fun ω _ => ?_
      unfold t excess
      rcases le_total (hits A R ω - b) 0 with h | h
      · simp [max_eq_right h]
      · rw [max_eq_left h]; ring
    _ ≤ _ := hh
    _ ≤ _ := by
      rw [sum_add_distrib, ← mul_sum, sum_const, card_univ, nsmul_eq_mul]
      have ht' : (∑ ω, (t ω)^2) ≤ (Fintype.card α : ℝ) * ((Fintype.card Ω : ℝ) * 4) :=
        h2.trans (mul_le_mul_of_nonneg_right h1 (by positivity))
      refine (mul_le_mul h1 (add_le_add (mul_le_mul_of_nonneg_left ht' (by norm_num : (0:ℝ) ≤ 36))
        le_rfl) (by positivity) (by positivity)).trans ?_
      nlinarith only [mul_nonneg (by positivity : 0 ≤ (Fintype.card Ω : ℝ))
        (mul_nonneg (by positivity : 0 ≤ (Fintype.card α : ℝ)) (sub_nonneg.mpr hm)),
        mul_nonneg (by positivity : 0 ≤ (Fintype.card Ω : ℝ))
          (sq_nonneg (Fintype.card α : ℝ))]

end LinearArboricity.Dense.Template
