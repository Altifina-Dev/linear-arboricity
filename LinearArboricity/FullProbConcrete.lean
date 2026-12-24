import LinearArboricity.FullProbExpectation

/-! Concrete instances of the expectation rules. The two samples
used in the independence proof exchange the coordinates in A. -/

open Finset Real
open scoped Classical

namespace LinearArboricity.FullProb

open LocalLemma Sampling

namespace Inputs

variable {J : Type*} {A : J → Type*} [Fintype J] [∀ j, Fintype (A j)]
    {p : ∀ j, A j → ℝ} {S T : Finset J} {X Y : (∀ j, A j) → ℝ}

def reads (S : Finset J) (X : (∀ j, A j) → ℝ) :=
  ∀ x y, (∀ j ∈ S, x j = y j) → X x = X y

lemma separate (hs : ∀ j, ∑ v, p j v = 1) (hd : Disjoint S T)
    (hx : reads S X) (hy : reads T Y) :
    mean (weight p) (fun x => X x * Y x) = mean (weight p) X * mean (weight p) Y := by
  let Ω := ∀ j, A j
  let w := weight p
  let F (z : Ω × Ω) := (w z.1 * X z.1) * (w z.2 * Y z.2)
  have he (z : Ω × Ω) : F (flip S z) = w z.1 * (w z.2 * (X z.2 * Y z.2)) := by
    have h₁ : X (flip S z).1 = X z.2 := hx _ _ fun j hj => by simp [LocalLemma.flip,mix,hj]
    have h₂ : Y (flip S z).2 = Y z.2 := hy _ _ fun j hj => by
      simp [LocalLemma.flip,mix,disjoint_right.mp hd hj]
    unfold F w
    rw [h₁,h₂,mul_mul_mul_comm,weight_flip,mul_assoc]
  have h := Equiv.sum_comp (invol (A := A) S).toPerm F
  change (∑ z : Ω × Ω, F (flip S z)) = ∑ z : Ω × Ω, F z at h
  simp_rw [he] at h
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type] at h
  have hw : ∑ i : Ω, w i = 1 := weight_sum hs
  simp only [F,← mul_sum,← sum_mul] at h
  rw [hw,one_mul] at h
  exact h

noncomputable def finite (hw : ∀ j v, 0 ≤ p j v) (hs : ∀ j, ∑ v, p j v = 1) :
    Inputs (∀ j, A j) J where
  E := mean (weight p)
  rv := reads
  const _ _ _ _ _ := rfl
  widen hab hf x y h := hf x y fun j hj => h j (hab hj)
  add hf hg x y h := congrArg₂ (· + ·) (hf x y h) (hg x y h)
  scale c hf x y h := congrArg (c * ·) (hf x y h)
  part hf x y h := congrArg (max · 0) (hf x y h)
  event t hf x y h := by simp only [hf x y h]
  exponential hf _ x y h := congrArg exp (hf x y h)
  mul hf hg _ x y h := congrArg₂ (· * ·) (hf x y h) (hg x y h)
  norm := mean_const (weight_sum hs)
  linear _ _ := mean_add _ _ _
  scalar c _ := mul_mean _ _ c
  mono _ _ h := mean_le (fun _ => prod_nonneg fun j _ => hw j _) h
  factor hd hx hy := ⟨fun x y h => congrArg₂ (· * ·)
    (hx x y fun j hj => h j (mem_union_left _ hj))
    (hy x y fun j hj => h j (mem_union_right _ hj)),separate hs hd hx hy⟩

variable {Ω : Type*} [Fintype Ω] {w : Ω → ℝ}

noncomputable def single (L : Type*) [Subsingleton L] (hw : ∀ x, 0 ≤ w x) (hs : ∑ x, w x = 1) : Inputs Ω L where
  E := mean w
  rv S f := S = ∅ → ∀ x y, f x = f y
  const _ _ _ _ _ := rfl
  widen hab hf h := hf (Subset.antisymm (h ▸ hab) (empty_subset _))
  add hf hg h x y := congrArg₂ (· + ·) (hf h x y) (hg h x y)
  scale c hf h x y := congrArg (c * ·) (hf h x y)
  part hf h x y := congrArg (max · 0) (hf h x y)
  event t hf h x y := by simp only [hf h x y]
  exponential hf _ h x y := congrArg exp (hf h x y)
  mul hf hg _ h x y := congrArg₂ (· * ·) (hf h x y) (hg h x y)
  norm := mean_const hs
  linear _ _ := mean_add _ _ _
  scalar c _ := mul_mean _ _ c
  mono _ _ h := mean_le hw h
  factor := by
    intro S T f g hd hf hg
    refine ⟨?_,?_⟩
    · intro h x y
      obtain ⟨h₁,h₂⟩ := union_eq_empty.mp h
      simp only [hf h₁ x y,hg h₂ x y]
    obtain ⟨x₀,_⟩ : (univ : Finset Ω).Nonempty := by
      by_contra hn
      rw [not_nonempty_iff_eq_empty.mp hn,sum_empty] at hs
      exact zero_ne_one hs
    by_cases h : S = ∅
    · rw [show f = (fun _ => f x₀) from funext (fun x => hf h x x₀),mean_const hs,mul_mean]
    have he : T = ∅ := by
      obtain ⟨x,hx⟩ := nonempty_iff_ne_empty.mpr h
      exact eq_empty_iff_forall_notMem.mpr fun y hy =>
        disjoint_left.mp hd hx (Subsingleton.elim y x ▸ hy)
    rw [show g = (fun _ => g x₀) from funext (fun x => hg he x x₀),mean_const hs,mean_mul]

end Inputs
end LinearArboricity.FullProb
