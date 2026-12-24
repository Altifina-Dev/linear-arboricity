import LinearArboricity.TwoPieces

/-! Rounding after restricting the arc set. -/

open Finset
open scoped Classical

namespace LinearArboricity.Balance

universe u v w
variable {E : Type u} {V : Type v} {W : Type w} [Fintype E] [Fintype V] [Fintype W]
    {s t : E → V} {u : V → W} {f : E → ℝ}

variable {X : Finset E} {b : E → Bool} {g : E → ℤ}

def Decides (X : Finset E) (f : E → ℝ) (b : E → Bool) : Prop :=
  ∀ e ∈ X, (f e = 0 → b e = false) ∧ (f e = 1 → b e = true)

def Realizes (X : Finset E) (g : E → ℤ) (b : E → Bool) : Prop :=
  ∀ e, (g e : ℝ) = masked X (fun e => if b e then 1 else 0) e

omit [Fintype E] in
theorem realize (hf : ∀ e ∈ X, 0 ≤ f e ∧ f e ≤ 1)
    (hg : ∀ e, g e = ⌊masked X f e⌋ ∨ g e = ⌈masked X f e⌉) :
    ∃ b, Decides X f b ∧ Realizes X g b := by
  let b e := decide (g e = 1)
  have hc (e : E) (he : e ∈ X) := unit_round (hf e he) (z := g e)
    (by simpa only [masked,if_pos he] using hg e)
  refine ⟨b,?_,?_⟩
  · intro e he
    exact ⟨fun h => by simp [b,(hc e he).2.1 h],fun h => by simp [b,(hc e he).2.2 h]⟩
  · intro e
    by_cases he : e ∈ X
    · rcases (hc e he).1 with h|h <;> simp [b,h,masked,he]
    · have h : g e = 0 := by simpa [he,masked] using hg e
      simp [masked,he,h]

noncomputable def fiber (X : Finset E) (s : E → V) (x : V) := X.filter (fun e => s e = x)

omit [Fintype E] [Fintype V] in
theorem piece_fiber (X : Finset E) (s : E → V) (b : E → Bool) (x : V) (i : Bool) :
    fiber (piece X b i) s x = piece (fiber X s x) b i := by
  ext e
  simp [fiber,piece,and_left_comm,and_comm]

omit [Fintype V] in
theorem Realizes.tally (h : Realizes X g b) (s : E → V) (x : V) :
    Balance.tally s (fun e => (g e : ℝ)) x = (piece (fiber X s x) b true).card := by
  rw [show (fun e => (g e : ℝ)) = masked X (fun e => if b e then 1 else 0) from funext h,tally_mask]
  simp only [← sum_filter,piece,fiber,sum_const,nsmul_eq_mul,mul_one]

end LinearArboricity.Balance
