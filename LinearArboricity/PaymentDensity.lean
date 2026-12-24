import LinearArboricity.PaymentTwo
import LinearArboricity.ForwardStart

/-! Local density at the remainder. Directed edge covers add, so
the kernel, outside positions and last pool may use unrelated
orders to witness sparsity on the same set. -/

open Finset SimpleGraph Real
open scoped Classical

namespace LinearArboricity.Payment.Prime

open Body Scale Waiting Splitting Terminal

universe u

variable {V : Type u} [Fintype V] {I : Type u} [Fintype I] {d p k : ℕ}
    {G H L M : SimpleGraph V} {X Y : Finset V}
    {A : Finset (Finset V)} {a : V → V → ℕ}
    {μ : I → V → ℝ} {N : I → ℝ} {K η : ℝ}


open Potential

def CoverRows (G : SimpleGraph V) (X : Finset V) (r : ℝ) :=
  ∃ S : V → Finset V, (∀ x ∈ X, ((S x).card:ℝ) ≤ r) ∧
    ∀ x ∈ X, ∀ y ∈ X, G.Adj x y → y ∈ S x ∨ x ∈ S y

variable {r t : ℝ}

omit [Fintype V] in
lemma CoverRows.union (g : CoverRows G X r) (h : CoverRows H X t) :
    CoverRows (G ⊔ H) X (r+t) := by
  obtain ⟨S,hs,us⟩ := g
  obtain ⟨T,ht,ut⟩ := h
  refine ⟨fun v => S v ∪ T v,fun x hx => ?_,fun x hx y hy he => ?_⟩
  · have hh : (((S x ∪ T x).card):ℝ) ≤ (S x).card + ((T x).card:ℝ) := by
      exact_mod_cast card_union_le (S x) (T x)
    exact hh.trans (add_le_add (hs x hx) (ht x hx))
  · rcases he with he | he
    · exact (us x hx y hy he).imp (mem_union_left _) (mem_union_left _)
    · exact (ut x hx y hy he).imp (mem_union_right _) (mem_union_right _)

omit [Fintype V] in
lemma CoverRows.sub (g : CoverRows G X r) (h : H ≤ G) :
    CoverRows H X r := by
  obtain ⟨S,hs,us⟩ := g
  exact ⟨S,hs,fun x hx y hy he => us x hx y hy (h he)⟩

lemma CoverRows.sparse (g : CoverRows G X r) (hx : X.Nonempty) (hr : 2*r < t) :
    ∃ x ∈ X, (degIn G X x:ℝ) < t := by
  obtain ⟨S,hs,hh⟩ := g
  let c (x y : V) := if y ∈ S x then (1:ℝ) else 0
  have one (x : V) (hx' : x ∈ X) : ∑ y ∈ X, c x y ≤ r := by
    unfold c
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
    exact (Nat.cast_le.mpr (card_le_card fun _ h => (mem_filter.mp h).2)).trans (hs _ hx')
  have two (x : V) (hx' : x ∈ X) :
      (degIn G X x:ℝ) ≤ ∑ y ∈ X, (c x y + c y x) := by
    rw [degIn_as_sum,Nat.cast_sum]
    refine sum_le_sum fun y hy => ?_
    by_cases he : G.Adj y x
    · rcases hh y hy x hx' he with hu|hu <;>
        simp only [c,if_pos he,Nat.cast_one,if_pos hu] <;> split_ifs <;> norm_num
    · simp only [c,if_neg he,Nat.cast_zero]
      split_ifs <;> norm_num
  have lim := sum_le_sum one
  rw [sum_const,nsmul_eq_mul] at lim
  have hu := sum_le_sum two
  simp only [sum_add_distrib] at hu
  rw [sum_comm (f := fun x y => c y x)] at hu
  by_contra! h
  have hl := sum_le_sum h
  rw [sum_const,nsmul_eq_mul] at hl
  linarith only [hu,lim,hl,mul_lt_mul_of_pos_left hr
    (Nat.cast_pos.mpr (card_pos.mpr hx) : (0:ℝ) < X.card)]

lemma CoverRows.by_degree (G : SimpleGraph V) (X : Finset V)
    (h : ∀ x, (G.degree x:ℝ) ≤ r) : CoverRows G X r := by
  refine ⟨fun v => G.neighborFinset v,fun x _ => ?_,fun x _ y _ he =>
    Or.inl ((mem_neighborFinset _ _ _).mpr he)⟩
  rw [card_neighborFinset_eq_degree]
  exact h x

variable {b : Setup V}

noncomputable def reservoir (b : Setup V) := aggregate (b.P.image (b.Q b.last))

lemma reservoir_rows (b : Setup V) (hX : (X.card:ℝ) ≤ (b.d:ℝ)^(0.01:ℝ)) :
    CoverRows (reservoir b) X (2*(Pool.cap b.d:ℝ) + 1) := by
  let r := 2*(Pool.cap b.d:ℝ) + 1
  obtain ⟨a,ha,hf⟩ := sparse_orientation (reservoir b) X r (by
    intro Y hy hn
    obtain ⟨v,hv,h⟩ := b.pools.sparse Y hn ((Nat.cast_le.mpr (card_le_card hy)).trans hX)
    exact ⟨v,hv,lt_of_le_of_lt (by exact_mod_cast h :
      (degIn (reservoir b) Y v:ℝ) ≤ 2*(Pool.cap b.d:ℝ)) (by unfold r; linarith)⟩)
  refine ⟨ahead (reservoir b) X a,fun x hx => (hf x hx).le,fun x hx y hy he => ?_⟩
  rcases lt_or_gt_of_ne (show a x ≠ a y from fun h => he.ne (ha x hx y hy h)) with h|h
  · exact Or.inl (mem_filter.mpr ⟨mem_inter.mpr ⟨(mem_neighborFinset _ _ _).mpr he,hy⟩,h⟩)
  · exact Or.inr (mem_filter.mpr ⟨mem_inter.mpr ⟨(mem_neighborFinset _ _ _).mpr he.symm,hx⟩,h⟩)

end LinearArboricity.Payment.Prime
