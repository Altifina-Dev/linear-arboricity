import LinearArboricity.Fair
import LinearArboricity.BinPieces
import LinearArboricity.TwoSided

/-! Splitting paired positions while imposing an upper capacity on
each copy and controlling every category at the same time. -/

open Finset
open scoped Classical

namespace LinearArboricity.Balance

universe u v w
variable {E : Type u} {V : Type v} {W : Type w} [Fintype E] [Fintype V] [Fintype W]
    {s t : E → V} {u : V → W} {f : E → ℝ}

variable {X : Finset E} {b : E → Bool} {g : E → ℤ}

omit [Fintype V] in
theorem Realizes.fair (h : Realizes X g b)
    (hh : Close s (masked X f) (fun e => g e)) (x : V) :
    Fair (fiber X s x) f b := by
  apply Balance.fair
  have he := hh x
  rw [h.tally,tally_mask] at he
  exact he

theorem nested_split (X : Finset E) (s : Bool → E → V) (u : V → W)
    (hf : ∀ e ∈ X, 0 ≤ f e ∧ f e ≤ 1) :
    ∃ b, Decides X f b ∧ ∀ i, (∀ x, Fair (fiber X (s i) x) f b) ∧
      ∀ y, Fair (fiber X (u ∘ s i) y) f b := by
  obtain ⟨g,hg,hc⟩ := two_sided s u (masked X f)
  obtain ⟨b,hb,hr⟩ := realize hf hg
  exact ⟨b,hb,fun i => ⟨hr.fair (hc i).1,hr.fair (hc i).2⟩⟩

end LinearArboricity.Balance
