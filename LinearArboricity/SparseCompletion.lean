import LinearArboricity.DoubleCount

/-! A size-dependent error term makes the density estimate invariant
under an arbitrary number of doublings (§7, the regular graph). -/

open Finset Real SimpleGraph
open scoped Classical

namespace LinearArboricity.Completion

universe u

variable {V : Type u} [Fintype V] {G : SimpleGraph V} {d : ℕ} {θ ρ : ℝ}

noncomputable def cost (n : ℕ) : ℝ := 6 * n * √(n : ℝ)

theorem cost_ordered {a b : ℕ} (h : a ≤ b) :
    cost a + cost b + 2 * a ≤ cost (a + b) := by
  by_cases ha : a = 0
  · simp [cost, ha]
  have ha' : (1 : ℝ) ≤ a := by exact_mod_cast (show 1 ≤ a by omega)
  have he : (a : ℝ) ≤ b := by exact_mod_cast h
  have hb : (0 : ℝ) ≤ b := by positivity
  have h₁ : 1 ≤ √(a : ℝ) := by simpa using Real.sqrt_le_sqrt ha'
  have h₂ : (4 / 3) * √(a : ℝ) ≤ √((a : ℝ) + b) := by
    refine (Real.le_sqrt (by positivity) (by positivity)).mpr ?_
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    linarith
  have h₃ := Real.sqrt_le_sqrt (show (b : ℝ) ≤ (a : ℝ) + b by linarith)
  unfold cost
  rw [Nat.cast_add]
  linarith only [mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg (α := ℝ) a),
    mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg (α := ℝ) a),
    mul_le_mul_of_nonneg_left h₃ hb]

theorem cost_bound (a b : ℕ) :
    cost a + cost b + 2 * (min a b : ℕ) ≤ cost (a + b) := by
  rcases le_total a b with h | h
  · rw [min_eq_left h]
    exact cost_ordered h
  · rw [min_eq_right h, Nat.add_comm a b, add_comm (cost a)]
    exact cost_ordered h

def Allowance (G : SimpleGraph V) (d : ℕ) (θ ρ : ℝ) : Prop :=
  ∀ Y : Finset V, (Y.card : ℝ) ≤ (1 + θ) * d →
    (∑ y ∈ Y, (degIn G Y y : ℝ)) ≤ (1 - ρ) * d * Y.card + cost Y.card

theorem Allowance.next (h : Allowance G d θ ρ) : Allowance (double G d) d θ ρ := by
  intro Y hy
  let A := slice Y false
  let B := slice Y true
  have he : Y.card = A.card + B.card := by
    conv_lhs => rw [split Y, card_union_of_disjoint (sides_disjoint _ _), card_map, card_map]
  have hi := Nat.cast_le (α := ℝ) |>.mpr (count G d A B)
  change ((∑ y ∈ A.map (side false) ∪ B.map (side true),
    degIn (double G d) (A.map (side false) ∪ B.map (side true)) y : ℕ) : ℝ) ≤ _ at hi
  rw [← show Y = A.map (side false) ∪ B.map (side true) from split Y] at hi
  have ha := h A (le_trans (Nat.cast_le.mpr (by omega : A.card ≤ Y.card)) hy)
  have hb := h B (le_trans (Nat.cast_le.mpr (by omega : B.card ≤ Y.card)) hy)
  rw [he, Nat.cast_add]
  rw [Nat.cast_add, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sum,
    Nat.cast_sum, Nat.cast_sum] at hi
  linarith only [hi, ha, hb, cost_bound A.card B.card]

theorem Allowance.recover (h : Allowance G d θ ρ) (ht : θ < 1 / 10)
    (hr : 0 < ρ) (hd : 288 ≤ ρ ^ 2 * d) (Y : Finset V)
    (hy : (Y.card : ℝ) ≤ (1 + θ) * d) : Cluster.Sparse G d (ρ / 2) Y := by
  rw [Cluster.sparse_iff]
  have hY : (Y.card : ℝ) ≤ 2 * d := by
    linarith only [hy, mul_le_mul_of_nonneg_right ht.le (Nat.cast_nonneg d),
      Nat.cast_nonneg (α := ℝ) d]
  have he : √(Y.card : ℝ) ≤ ρ * d / 12 := by
    rw [Real.sqrt_le_left (by positivity)]
    linarith only [hY, mul_le_mul_of_nonneg_right hd (Nat.cast_nonneg d)]
  have hb := h Y hy
  unfold cost at hb
  linarith only [hb, mul_le_mul_of_nonneg_left he (Nat.cast_nonneg Y.card)]

theorem grow (k : ℕ) [Nonempty V] (hd : ∀ v, G.degree v ≤ d)
    (hk : ∀ v, d ≤ G.degree v + k) (h : Allowance G d θ ρ) :
    ∃ (W : Type u) (_ : Fintype W) (_ : Nonempty W) (H : SimpleGraph W),
      H.IsRegularOfDegree d ∧ Nonempty (G ↪g H) ∧ Allowance H d θ ρ := by
  induction k generalizing V with
  | zero =>
    exact ⟨V, inferInstance, inferInstance, G, fun v => Nat.le_antisymm (hd v)
      (by simpa using hk v), ⟨Embedding.refl⟩, h⟩
  | succ k ih =>
    have h₁ : ∀ z, (double G d).degree z ≤ d := by
      rintro ⟨v, b⟩
      rw [degree_double]
      have := hd v
      split <;> omega
    have h₂ : ∀ z, d ≤ (double G d).degree z + k := by
      rintro ⟨v, b⟩
      rw [degree_double]
      have := hk v
      split <;> omega
    obtain ⟨W, fW, nW, H, hreg, ⟨e⟩, hH⟩ := ih h₁ h₂ h.next
    exact ⟨W, fW, nW, H, hreg, ⟨(firstCopy G d).trans e⟩, hH⟩

/-- Equation (regular) of v44 with the explicit sufficient inequality ρ²d ≥ 288. -/
theorem sparse_completion [Nonempty V] (hG : ∀ v, G.degree v ≤ d)
    (ht : θ < 1 / 10) (hr : 0 < ρ) (hd : 288 ≤ ρ ^ 2 * d)
    (hs : ∀ Y : Finset V, (Y.card : ℝ) ≤ (1 + θ) * d → Cluster.Sparse G d ρ Y) :
    ∃ (W : Type u) (_ : Fintype W) (_ : Nonempty W) (H : SimpleGraph W),
      H.IsRegularOfDegree d ∧ Nonempty (G ↪g H) ∧
        ∀ Y : Finset W, (Y.card : ℝ) ≤ (1 + θ) * d → Cluster.Sparse H d (ρ / 2) Y := by
  have ha : Allowance G d θ ρ := by
    intro Y hy
    refine ((Cluster.sparse_iff G d ρ Y).mp (hs Y hy)).trans (le_add_of_nonneg_right ?_)
    unfold cost
    positivity
  obtain ⟨W, fW, nW, H, hreg, he, h⟩ := grow d hG (fun _ => Nat.le_add_left _ _) ha
  exact ⟨W, fW, nW, H, hreg, he, h.recover ht hr hd⟩

end LinearArboricity.Completion
