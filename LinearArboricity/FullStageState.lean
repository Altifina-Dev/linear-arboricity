import LinearArboricity.FullScopeStage
import LinearArboricity.FullBuildScales

/-! States of the construction at the start of a stage, v44 §8.
All bounds for a waiting group are retained until its own stage.
The statements for neighbors and blocked tags even hold for the
original groups whose stages have already passed. -/

open Finset SimpleGraph Real
open scoped Classical

namespace LinearArboricity.Payment
open Sockets Waiting Body

universe u

variable {V : Type u} [Fintype V] {b : Setup V} {i : ℕ}
    {σ : Spec V} {Y : b.Time → Bag V} {T : Bag V} {u₀ : Dir V} {δ : ℝ}

structure Conditions (s : Position b i) (σ : Spec V) (Y : b.Time → Bag V) (T : Bag V) : Prop where
  unused : ∀ j : b.BodyID, Waiting.State j.val (fun a => b.Q a j.val) (b.tags j) (b.reserve j) i (s.D j)
  balanced : ∀ j : b.BodyID, Tagged j.val b.d b.n b.ks (b.tags j) (b.reserve j)
  neighbors : ∀ j : Label b.ks, ∀ v,
    (degIn (group b.H b.R b.E j) s.X v : ℝ) ≤ iota b.w * cost b.ks b.n j / sep b.w i ∧
    (degIn (group b.H b.R b.E j) s.X v : ℝ) ≤ iota b.w * cost b.ks b.n j ∧
    (degIn (core b.H b.S b.R b.E j) s.X v : ℝ) ≤
      iota b.w * (core b.H b.S b.R b.E j).degree v
  receiver : Transfer.Receiver b.G s.L s.M s.X
  blocked : ∀ j : b.BodyID,
    (∑ v ∈ s.X, (b.reserve j v:ℝ)) ≤ iota b.w * b.n * weight b.d j.val ∧
    ∀ a, ∑ v ∈ s.X, (b.tags j a v:ℝ) ≤ iota b.w * b.ks.get a * weight b.d j.val
  sockets : Sockets.Small σ T (8*(b.n/b.w+1)) ∧ ∀ j, Sockets.Small σ (Y j) (8*(b.ks.get j/b.w+1))

theorem Position.conditions (s : Position b i) (hi : i ≤ b.ks.length) (hδ : δ ≤ 3/b.w)
    (ht : Sockets.Ready σ u₀ b.o δ b.n b.R T)
    (hy : ∀ j, Sockets.Ready σ u₀ b.o δ (b.ks.get j) (b.E j) (Y j)) :
    Conditions s σ Y T := by
  have hw := zero_lt_one.trans b.scales.positive
  have h (k : ℕ) : δ * k + 8 ≤ 8*((k:ℝ)/b.w+1) := by
    have hu := mul_le_mul_of_nonneg_right hδ (Nat.cast_nonneg k)
    rw [div_mul_eq_mul_div,mul_div_assoc] at hu
    linarith only [hu,div_nonneg (Nat.cast_nonneg k) hw.le]
  exact ⟨s.state,fun j => b.ready.tagged _ j.property,s.neighbors hi,s.receiver,
    s.blocked hi,ht.2.weaken (h _),fun j => (hy j).2.weaken (h _)⟩

theorem separation_rate {w : ℝ} (hw : 36 ≤ w) (i : ℕ) :
    3/w * sep w i ≤ 1/2 := by
  have hw' : 1 < w := by linarith
  have hp := zero_lt_one.trans hw'
  have he : exponent i ≤ 1/2 := by
    unfold exponent
    have hh : (4:ℝ) ≤ i+4 := le_add_of_nonneg_left (Nat.cast_nonneg _)
    linarith only [one_div_le_one_div_of_le (by norm_num) hh]
  have hs : (sep w i:ℝ) ≤ √w := by
    rw [Real.sqrt_eq_rpow]
    exact (sep_bounds hw' i).1.trans (Real.rpow_le_rpow_of_exponent_le hw'.le he)
  have hu : 6 ≤ √w := by
    rw [Real.le_sqrt (by norm_num) hp.le]
    linarith
  rw [div_mul_eq_mul_div,div_le_iff₀ hp]
  nlinarith only [Real.sq_sqrt hp.le,hu,hs]

end LinearArboricity.Payment

namespace LinearArboricity.Channel
open Payment Fragments Scale Splitting

universe u

variable {V : Type u} [Fintype V] {b : Setup V} {i : b.Time} {s : Position b i.val}
    {A : Finset (Finset V)} {D : b.Tasks i} {n : ℕ}

noncomputable local instance (priority := 2500) adjDec (L : SimpleGraph V) : DecidableRel L.Adj :=
  fun _ _ => Classical.propDecidable _

theorem Course.test_degree (c : Course b i s A D n) (j : b.BodyID) (v : V) :
    (D j).J.degree v < b.d := by
  rw [c.matches_task.body]
  exact lt_of_le_of_lt (degree_le_of_le (b.prepared.bundle.family.sub _ j.property))
    (b.prepared.bounded v)

end LinearArboricity.Channel
