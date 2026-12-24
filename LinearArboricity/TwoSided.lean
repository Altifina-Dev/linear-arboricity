import LinearArboricity.NestedBins

/-! A bipartite graph with two nested incidence constraints on each
side. Rounding on the two sides is simultaneous. -/

open Finset
open scoped Classical

namespace LinearArboricity.Balance

universe u v w
variable {E : Type u} {V : Type v} {W : Type w} [Fintype E] [Fintype V] [Fintype W]
    {s t : E → V} {u : V → W} {f : E → ℝ}

omit [Fintype V] in
theorem copy_out (s t : E → V) (f : E → ℝ) (x : V) :
    net (Sum.inl ∘ s) (Sum.inr ∘ t) f (.inl x) = tally s f x := by
  simp [net,tally]

omit [Fintype V] in
theorem copy_in (s t : E → V) (f : E → ℝ) (x : V) :
    net (Sum.inl ∘ s) (Sum.inr ∘ t) f (.inr x) = -tally t f x := by
  simp [net,tally]

def Close (s : E → V) (f g : E → ℝ) : Prop :=
  ∀ x, |tally s g x - tally s f x| < 1

omit [Fintype V] in
theorem close_pair (s t : E → V) (f g : E → ℝ)
    (h : ∀ x, |net (Sum.inl ∘ s) (Sum.inr ∘ t) g x -
      net (Sum.inl ∘ s) (Sum.inr ∘ t) f x| < 1) : Close s f g ∧ Close t f g := by
  constructor
  · intro x
    simpa only [copy_out] using h (.inl x)
  · intro x
    have hh := h (.inr x)
    rw [copy_in,copy_in,neg_sub_neg,abs_sub_comm] at hh
    exact hh

theorem two_sided (s : Bool → E → V) (u : V → W) (f : E → ℝ) :
    ∃ g : E → ℤ, (∀ e, g e = ⌊f e⌋ ∨ g e = ⌈f e⌉) ∧
      ∀ i, Close (s i) f (fun e => g e) ∧ Close (u ∘ s i) f (fun e => g e) := by
  obtain ⟨g,hg⟩ := nested (Sum.inl ∘ s false) (Sum.inr ∘ s true) (Sum.map u u) f
  have hh := close_pair (s false) (s true) f (fun e => g e) hg.bin
  have ht := close_pair (u ∘ s false) (u ∘ s true) f (fun e => g e) hg.total
  exact ⟨g,hg.edge,fun i => by cases i; exact ⟨hh.1,ht.1⟩; exact ⟨hh.2,ht.2⟩⟩

end LinearArboricity.Balance
