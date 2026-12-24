import LinearArboricity.BothRows

/-! The two random choices of §9.2. The second choice may depend on the
entire outcome of the first, including any intervening transfer round. -/

open Finset Real SimpleGraph
open scoped Classical

namespace LinearArboricity.Splitting
open LocalLemma Sampling Potential

universe u

variable {J V I : Type u} [Fintype J] [Fintype V] [Fintype I] {G : SimpleGraph V}
    {E : Finset (Sym2 V)} {x p α σ b : ℝ} {τ : Bool → ℝ} {s g : ℕ}

structure Parent (G : SimpleGraph V) (E : Finset (Sym2 V)) (s g : ℕ)
    (x α p b σ : ℝ) (τ : Bool → ℝ) : Prop where
  large : 16 ≤ x
  short : ((s*g+1 : ℕ) : ℝ) ≤ exp (x^2)
  prob : 0 ≤ p
  prob' : p ≤ 1
  part : 0 ≤ α
  part' : α ≤ 1
  budget : 0 < b
  next : ∀ i, 0 ≤ τ i
  potential : ∀ y, phi G y s g E σ ≤ b
  decrease : ∀ i, (share α i + p) * τ i ≤ σ

variable {R : I → Finset (Sym2 V)} {W : I → Sym2 V → ℝ} {v : I → ℝ}
    {z : Sym2 V → Bool}

def First (G : SimpleGraph V) (E : Finset (Sym2 V)) (s g : ℕ)
    (x α b : ℝ) (τ : Bool → ℝ) (z : Sym2 V → Bool) : Prop :=
  ∀ i, passes G E s g (b*exp (x^3)) (fun e => firstFactor α (τ i) i (z e))

theorem Parent.flexible (h : Parent G E s g x α p b σ τ) (r : Rows x R W v) :
    ∃ z, First G E s g x α b τ z ∧ Satisfies p R W v z := by
  exact choose h.large h.short h.prob h.prob' r
    (fun i z => passes G E s g (b*exp (x^3)) (fun e => firstFactor α (τ i) i (z e)))
    fun i => flex_batch h.prob h.prob' h.part h.part' (h.next i) h.budget (exp_pos _)
      (row_size h.short) h.potential i (h.decrease i)

def Second (G : SimpleGraph V) (E M : Finset (Sym2 V)) (s g : ℕ)
    (x b : ℝ) (τ : Bool → ℝ) (z u : Sym2 V → Bool) : Prop :=
  ∀ i, passes G E s g (b*exp (x^3)*exp (x^3))
    (fun e => lastFactor M z (τ i) i e (u e))

theorem Parent.assign (h : Parent G E s g x α p b σ τ) (r : Rows x R W v)
    (ha : First G E s g x α b τ z) (M : Finset (Sym2 V)) :
    ∃ u, Second G E M s g x b τ z u ∧ Satisfies α R W v u := by
  exact choose h.large h.short h.part h.part' r
    (fun i u => passes G E s g (b*exp (x^3)*exp (x^3))
      (fun e => lastFactor M z (τ i) i e (u e)))
    fun i => assigned_batch h.part h.part' (h.next i) h.budget (exp_pos _)
      (row_size h.short) M z i (ha i)

theorem Parent.child (h : Parent G E s g x α p b σ τ) {u : Sym2 V → Bool}
    {M F : Finset (Sym2 V)} (ha : Second G E M s g x b τ z u) {i : Bool}
    (hs : F ⊆ E) (he : ∀ e ∈ F, e ∉ M ∧ (z e ∨ u e = i)) (y : V) :
    phi G y s g F (τ i) ≤ b * exp (2*x^3) := by
  have hb := h.budget
  rw [two_mul,exp_add,← mul_assoc]
  refine Potential.child (by positivity) (ha i) ?_ hs ?_ y
  · intro j
    unfold lastFactor
    split_ifs <;> first | exact h.next i | exact le_rfl
  · intro e hh
    simp only [lastFactor,if_neg (he e hh).1,if_pos (he e hh).2]

end LinearArboricity.Splitting
