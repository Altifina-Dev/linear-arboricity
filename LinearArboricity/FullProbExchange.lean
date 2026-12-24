import LinearArboricity.FullProbUniform

/-! Conditional means for a uniform bijection. Two possible values of
the next observation give fibers which correspond by a transposition. -/

open Finset Real
open scoped Classical

namespace LinearArboricity.FullProb

open LocalLemma Sampling

variable {S T : Type*} [Fintype S] [Fintype T] {a z t : ℝ} {X : (S ≃ T) → ℝ}
    {U : Finset S} {i : S} {b x y : S ≃ T}

noncomputable def fiber (U : Finset S) (b : S ≃ T) :=
  univ.filter fun x : S ≃ T => ∀ i ∉ U, x i = b i

lemma in_fiber : x ∈ fiber U b ↔ ∀ i ∉ U, x i = b i := by simp [fiber]

lemma self_fiber (U : Finset S) (b : S ≃ T) : b ∈ fiber U b := in_fiber.mpr fun _ _ => rfl

lemma restrict_fiber (hi : i ∉ U) (hx : x ∈ fiber (insert i U) b) :
    ((fiber (insert i U) b).filter fun f => f i = x i) = fiber U x := by
  ext f
  rw [mem_filter,in_fiber,in_fiber]
  constructor
  · intro h j hj
    by_cases he : j = i
    · exact he.symm ▸ h.2
    have hu : j ∉ insert i U := by simp [he,hj]
    exact (h.1 j hu).trans ((in_fiber.mp hx j hu).symm)
  · intro h
    refine ⟨?_,h i hi⟩
    intro j hj
    exact (h j (fun h => hj (mem_insert_of_mem h))).trans (in_fiber.mp hx j hj)

lemma switched (hx : x ∈ fiber (insert i U) b) (hy : y ∈ fiber (insert i U) b)
    (f : S ≃ T) (hf : f ∈ fiber U x) :
    f.trans (Equiv.swap (x i) (y i)) ∈ fiber U y := by
  refine in_fiber.mpr fun j hj => ?_
  rw [Equiv.trans_apply,in_fiber.mp hf j hj]
  by_cases he : j = i
  · subst j
    rw [Equiv.swap_apply_left]
  have hu : j ∉ insert i U := by simp [he,hj]
  have hh : x j = y j := (in_fiber.mp hx j hu).trans (in_fiber.mp hy j hu).symm
  rw [Equiv.swap_apply_of_ne_of_ne (x.injective.ne he) (hh ▸ y.injective.ne he)]
  exact hh

omit [Fintype S] [Fintype T] in
lemma conjugate (f : S ≃ T) (u v : T) :
    f.trans (Equiv.swap u v) = (Equiv.swap (f.symm u) (f.symm v)).trans f := by
  ext j
  simp only [Equiv.trans_apply,Equiv.swap_apply_def,← Equiv.apply_eq_iff_eq_symm_apply,
    apply_ite f,Equiv.apply_symm_apply]

lemma avg_exchange
    (hc : ∀ (f : S ≃ T) (j k : S), |X f - X ((Equiv.swap j k).trans f)| ≤ a)
    (hx : x ∈ fiber (insert i U) b) (hy : y ∈ fiber (insert i U) b) :
    |average (fiber U x) X - average (fiber U y) X| ≤ a := by
  let e (f : S ≃ T) := f.trans (Equiv.swap (x i) (y i))
  have hl (f : S ≃ T) (_ : f ∈ fiber U x) : e (e f) = f := by ext; simp [e]
  have hr (f : S ≃ T) (_ : f ∈ fiber U y) : e (e f) = f := by ext; simp [e]
  have h₁ (f) (hf : f ∈ fiber U x) : e f ∈ fiber U y := switched hx hy f hf
  have h₂ (f) (hf : f ∈ fiber U y) : e f ∈ fiber U x := by
    unfold e
    rw [Equiv.swap_comm]
    exact switched hy hx f hf
  have he : average (fiber U x) (fun f => X (e f)) = average (fiber U y) X := by
    rw [avg_sum,avg_sum,card_bij' (fun f _ => e f) (fun f _ => e f) h₁ h₂ hl hr]
    exact congrArg (· / ((fiber U y).card:ℝ))
      (sum_bij' (fun f _ => e f) (fun f _ => e f) h₁ h₂ hl hr (fun _ _ => rfl))
  rw [← he]
  exact avg_diff ⟨x,self_fiber _ _⟩ fun f _ => by
    unfold e
    rw [conjugate]
    exact hc f _ _

end LinearArboricity.FullProb
