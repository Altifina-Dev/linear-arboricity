import LinearArboricity.Price

/-! Generating the possible vertex and edge sets of an ear. Keeping only
the two sets suffices for the next ear. -/

open Finset SimpleGraph
open scoped Classical

namespace LinearArboricity.Potential

universe u
variable {V : Type u} [Fintype V] {G : SimpleGraph V} {U : Finset V}
    {x y : V} {D : ℝ} {w : V → V → ℝ}

noncomputable def addStep (x y : V) (r : Record V) : Record V :=
  (insert x r.1,insert s(x,y) r.2)

noncomputable def generate (G : SimpleGraph V) (U : Finset V) (w : V → V → ℝ) :
    ℕ → V → ℝ → Finset (Record V)
  | 0, x, t => if 1 ≤ t then {({x},∅)} else ∅
  | m + 1, x, t =>
    (G.neighborFinset x ∩ U).biUnion fun y =>
      (generate G U w m y (t * w x y)).image (addStep x y)

theorem mem_generate (p : G.Walk x y) (h : ∀ a ∈ p.support, a ∈ U)
    (t : ℝ) (ht : 1 ≤ t * price w p) :
    record p ∈ generate G U w p.length x t := by
  induction p generalizing t with
  | nil =>
    rw [price_nil,mul_one] at ht
    simp [record,generate,ht]
  | @cons a b c e p ih =>
    have h' (x) (hx : x ∈ p.support) : x ∈ U := h x (List.mem_cons_of_mem _ hx)
    rw [price_cons,← mul_assoc] at ht
    rw [Walk.length_cons,generate]
    refine mem_biUnion.mpr ⟨b,mem_inter.mpr ⟨(G.mem_neighborFinset a b).mpr e,
      h' b p.start_mem_support⟩,mem_image.mpr ⟨_,ih h' _ ht,?_⟩⟩
    simp [record,addStep]

theorem Weights.generate_le (a : Weights G U w D) (m : ℕ) (hx : x ∈ U)
    {t : ℝ} (ht : 0 ≤ t) : ((generate G U w m x t).card : ℝ) ≤ t * D ^ m := by
  induction m generalizing x t with
  | zero =>
    rw [generate]
    split <;> simp_all
  | succ m ih =>
    let S := G.neighborFinset x ∩ U
    let T y := (generate G U w m y (t * w x y)).image (addStep x y)
    rw [generate]
    calc
      _ ≤ ∑ y ∈ S, ((T y).card : ℝ) := by
        exact_mod_cast (card_biUnion_le : (S.biUnion T).card ≤ ∑ y ∈ S, (T y).card)
      _ ≤ ∑ y ∈ S, t * w x y * D ^ m := by
        exact sum_le_sum fun y hy => le_trans (Nat.cast_le.mpr card_image_le)
          (ih (mem_inter.mp hy).2 (mul_nonneg ht (a.nonneg _ _)))
      _ = t * (∑ y ∈ S, w x y) * D ^ m := by rw [← sum_mul,← mul_sum]
      _ ≤ _ := by
        rw [pow_succ',← mul_assoc]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (a.bound x hx) ht)
          (pow_nonneg a.positive _)

end LinearArboricity.Potential
