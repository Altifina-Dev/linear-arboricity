import LinearArboricity.PotentialStep

/-! Edges moved to the receiver disappear from the second experiment.
A flexible edge left in the group can enter either child. -/

open Finset SimpleGraph
open scoped Classical

namespace LinearArboricity.Potential

universe u

variable {V : Type u} [Fintype V] {G : SimpleGraph V} {U : Finset V}
    {x : V} {D : ℝ} {w : V → V → ℝ} {m s k g : ℕ}

open LocalLemma Real Sampling

variable {E : Finset (Sym2 V)} {a b t α p σ τ : ℝ}

noncomputable def share (α : ℝ) (i : Bool) : ℝ := coin α i

noncomputable def firstFactor (α τ : ℝ) (i y : Bool) : ℝ :=
  if y then τ else share α i * τ

noncomputable def lastFactor (M : Finset (Sym2 V)) (z : Sym2 V → Bool) (τ : ℝ)
    (i : Bool) (e : Sym2 V) (y : Bool) : ℝ :=
  if e ∈ M then 0 else if z e ∨ y = i then τ else 0

theorem first_mean (hp : 0 ≤ p) (hα : 0 ≤ α) (hα' : α ≤ 1) (hτ : 0 ≤ τ)
    (i : Bool) :
    mean (coin p) (firstFactor α τ i) ≤ (share α i + p) * τ := by
  have hh : 0 ≤ share α i := coin_pos hα hα' _
  simp only [mean,Fintype.sum_bool,firstFactor,Bool.false_eq_true,if_false,if_true]
  change p * τ + (1-p)*(share α i*τ) ≤ _
  linarith only [mul_nonneg (mul_nonneg hp hh) hτ]

omit [Fintype V] in
theorem second_mean (hα : 0 ≤ α) (hα' : α ≤ 1) (hτ : 0 ≤ τ)
    (M : Finset (Sym2 V)) (z : Sym2 V → Bool) (i : Bool) (e : Sym2 V) :
    mean (coin α) (lastFactor M z τ i e) ≤ firstFactor α τ i (z e) := by
  by_cases hm : e ∈ M
  · have hh : 0 ≤ share α i := coin_pos hα hα' _
    simp only [mean,lastFactor,hm,if_true,mul_zero,sum_const_zero,firstFactor]
    split <;> positivity
  · cases h : z e <;> cases i <;>
      simp [mean,lastFactor,h,hm,firstFactor,share,coin] <;> linarith

theorem flex_batch (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hα : 0 ≤ α) (hα' : α ≤ 1) (hτ : 0 ≤ τ)
    (hb : 0 < b) (ha : 0 < a) (hn : ((s*g : ℕ) : ℝ) ≤ t)
    (h : ∀ x, phi G x s g E σ ≤ b) (i : Bool)
    (hle : (share α i + p) * τ ≤ σ) :
    Batch (fun _ => coin p)
      (fun z => passes G E s g (b*a) (fun j => firstFactor α τ i (z j)))
      (1/a) (((s*g+1 : ℕ) : ℝ)*(1/a)) t := by
  have hh : 0 ≤ share α i := coin_pos hα hα' _
  exact experiment (fun _ => coin_pos hp hp') (fun _ => coin_sum p)
    (fun _ => firstFactor α τ i) (fun _ _ => by dsimp only [firstFactor]; split <;> positivity)
    hb ha hn (phi_ratio hb h) (fun _ _ => (first_mean hp hα hα' hτ i).trans hle)

theorem assigned_batch (hα : 0 ≤ α) (hα' : α ≤ 1) (hτ : 0 ≤ τ)
    (hb : 0 < b) (ha : 0 < a) (hn : ((s*g : ℕ) : ℝ) ≤ t)
    (M : Finset (Sym2 V)) (z : Sym2 V → Bool) (i : Bool)
    (h : passes G E s g (b*a) (fun j => firstFactor α τ i (z j))) :
    Batch (fun _ => coin α)
      (fun u => passes G E s g (b*a*a) (fun j => lastFactor M z τ i j (u j)))
      (1/a) (((s*g+1 : ℕ) : ℝ)*(1/a)) t := by
  refine experiment (fun _ => coin_pos hα hα') (fun _ => coin_sum α)
    (lastFactor M z τ i) ?_ (mul_pos hb ha) ha hn (fun x => (h x).le)
    (fun j _ => second_mean hα hα' hτ M z i j)
  intro j y
  unfold lastFactor
  split_ifs <;> first | exact hτ | exact le_rfl

end LinearArboricity.Potential
