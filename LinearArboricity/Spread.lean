import LinearArboricity.Contract

/-! Claim on walk spread, in the form needed for the second experiment.
Only the orientation on the ball at the starting vertex is used. -/

open Finset
open scoped Classical

namespace LinearArboricity.Diffusion

universe u

variable {V : Type u} [Fintype V] {T R : V → V → ℝ} {a b d δ : ℝ} {m n : ℕ}

variable {h : V → ℝ} {w : V → V → ℝ} {X Y U : Finset V}

structure Balls (T : V → V → ℝ) (B : ℕ → Finset V) : Prop where
  nested : Monotone B
  step : ∀ i, ∀ x ∈ B i, ∀ y, T x y ≠ 0 → y ∈ B (i+1)

variable {B : ℕ → Finset V}

theorem Balls.decay (z : Balls T B) (c : Chain T h) (ha : 0 ≤ a)
    (r : Region T (B n) w a) (y : V) :
    normSq h (B 0) (fun x => steps T n x y) ≤ (a^2)^n * h y := by
  suffices ∀ i k, i+k=n → normSq h (B i) (fun x => steps T k x y) ≤ (a^2)^k * h y from
    this 0 n (by simp)
  intro i k
  induction k generalizing i with
  | zero =>
    intro _
    rw [pow_zero,one_mul]
    apply le_trans (b := normSq h univ (fun x => steps T 0 x y))
    · exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ =>
        mul_nonneg (c.pos _).le (sq_nonneg _)
    · simp [normSq,steps,ite_pow]
  | succ k ih =>
    intro he
    have hr := r.restrict c (z.nested (show i+1 ≤ n by omega))
    have hh := hr.contract c ha (z.nested (Nat.le_succ i)) (z.step i)
      (fun x => steps T k x y)
    rw [pow_succ',mul_assoc]
    exact hh.trans (mul_le_mul_of_nonneg_left (ih (i+1) (by omega)) (sq_nonneg _))

theorem Balls.spread (z : Balls T B) (c : Chain T h) (ha : 0 ≤ a)
    (r : Region T (B n) w a) {x y : V} (hx : x ∈ B 0)
    (hmin : 1 ≤ h x) (hmax : h y ≤ d) (hd : 1 ≤ d) :
    steps T n x y ≤ a^n * d := by
  have he := z.decay c ha r y
  have hh : steps T n x y ^ 2 ≤ h x * steps T n x y ^ 2 :=
    le_mul_of_one_le_left (sq_nonneg _) hmin
  have h' : h x * steps T n x y ^ 2 ≤ normSq h (B 0) (fun u => steps T n u y) :=
    single_le_sum (f := fun u => h u * steps T n u y ^ 2)
      (fun i _ => mul_nonneg (c.pos i).le (sq_nonneg _)) hx
  have hd' := zero_le_one.trans hd
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,← pow_mul,Nat.mul_comm,pow_mul]
  exact ((hh.trans h').trans he).trans (mul_le_mul_of_nonneg_left
    (hmax.trans (by nlinarith only [hd] : d ≤ d^2)) (by positivity))

end LinearArboricity.Diffusion
