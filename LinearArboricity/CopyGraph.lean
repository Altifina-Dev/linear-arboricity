import LinearArboricity.FlexLower

/-! Copy graph with named edges. A name occurs at most once at a copy.
Its two copies may be in any finite type. -/

open Finset Real SimpleGraph
open scoped Classical

namespace LinearArboricity.Splitting
open Diffusion Potential

universe u

variable {V J I : Type u} [Fintype V] [Fintype J] [Fintype I] {F : SimpleGraph V}
    {h n : V → ℝ} {S : V → Finset J} {R : I → Finset J} {D K : ℕ} {a c x : ℝ}

variable {A : V → V → J} {U : Finset V} {T : V → Finset J} {z : J → Bool}

structure Names (F : SimpleGraph V) (A : V → V → J) (S : V → Finset J) : Prop where
  symm : ∀ i j, F.Adj i j → A i j = A j i
  edge : ∀ i j, F.Adj i j → A i j ∈ S i
  inj : ∀ i j k, F.Adj i j → F.Adj i k → A i j = A i k → j = k

def selected (F : SimpleGraph V) (A : V → V → J) (z : J → Bool) : SimpleGraph V where
  Adj i j := F.Adj i j ∧ z (A i j) ∧ z (A j i)
  symm _ _ h := ⟨h.1.symm,h.2.2,h.2.1⟩
  loopless _ h := h.1.ne rfl

omit [Fintype V] [Fintype J] in
theorem selected_le (F : SimpleGraph V) (A : V → V → J) (z : J → Bool) :
    selected F A z ≤ F := fun _ _ he => he.1

omit [Fintype J] in
theorem Names.count (a : Names F A S) (z : J → Bool) (x : V)
    (Y : Finset V) (Q : Finset J) (hq : ∀ y ∈ Y, F.Adj x y → A x y ∈ Q) :
    (((selected F A z).neighborFinset x ∩ Y).card : ℝ) ≤ hits Q z true := by
  apply Nat.cast_le.mpr
  apply card_le_card_of_injOn (A x)
  · intro y hy
    obtain ⟨hy,hY⟩ := mem_inter.mp hy
    have hh := (mem_neighborFinset _ _ _).mp hy
    exact mem_filter.mpr ⟨hq y hY hh.1,hh.2.1⟩
  · intro y hy w hw he
    exact a.inj x y w ((mem_neighborFinset _ _ _).mp (mem_inter.mp hy).1).1
      ((mem_neighborFinset _ _ _).mp (mem_inter.mp hw).1).1 he

omit [Fintype J] in
theorem hit_count (S : Finset J) (z : J → Bool) :
    hits S z true + hits S z false = S.card := by
  unfold hits
  rw [← Nat.cast_add]
  congr 1
  rw [card_filter,card_filter,← sum_add_distrib]
  conv_rhs => rw [show S.card = ∑ _j ∈ S, (1:ℕ) by simp]
  exact sum_congr rfl fun j _ => by cases z j <;> simp

omit [Fintype J] in
theorem Names.flex_degree (a : Names F A S) (real : ∀ i, ((S i).card : ℝ) ≤ n i)
    (z : J → Bool) (x : V) :
    ((selected F A z).degree x : ℝ) ≤ flex n S z x := by
  have hh := a.count z x univ (S x) (fun y _ => a.edge x y)
  rw [inter_univ,card_neighborFinset_eq_degree] at hh
  change _ ≤ n x - hits (S x) z false
  linarith only [hh,hit_count (S x) z,real x]

end LinearArboricity.Splitting
