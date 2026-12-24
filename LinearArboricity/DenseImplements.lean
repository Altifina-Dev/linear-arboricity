import LinearArboricity.DenseFlow

/-! A color change at one vertex contributes ±1 to its two coordinates.
Realizing the paired changes realizes the original requests. -/

open scoped Classical
open Finset

namespace LinearArboricity.Dense.Template

open Polygon

universe u

variable {V : Type u} [Fintype V] {U : Finset V} {q m n : ℕ}
    {L K : Fin q → SimpleGraph V} {r : Fin q → V → ℕ} {f : Frame U q n}
    {B : Book L r} {μ δ : ℝ} {ω : Placement n} {P : Finset (Cell n)}

noncomputable def testAt (x : V) (i : Fin q) (y : V) (j : Fin q) : ℤ :=
  if y = x then if j = i then 1 else 0 else 0

def Implements (D : Plan f ω P B m μ δ) (R : Rotor D.polygons)
    (z : Triple (Requests L r) → Label n) (K : Fin q → SimpleGraph V) : Prop :=
  ∀ x i, ((K i).degree x : ℤ) - (L i).degree x =
    ∑ a ∈ arrows D.polygons, delta (testAt x i) (D.changeAt R z a)

lemma Plan.effects (D : Plan f ω P B m μ δ) (R : Rotor D.polygons)
    (z : Triple (Requests L r) → Label n) (K : Fin q → SimpleGraph V) :
    Implements D R z K ↔ Realizes B K := by
  unfold Implements Realizes
  refine forall_congr' fun x => forall_congr' fun i => ?_
  rw [D.net, Fintype.sum_sigma]
  have he (y : V) (_ : y ∈ univ) (hne : y ≠ x) :
      ∑ e : Excesses L r y, (testAt x i y (B.dest ⟨y, e⟩) -
        testAt x i y (source (K := L) (r := r) ⟨y, e⟩)) = 0 := by simp [testAt, hne]
  rw [sum_eq_single x he (by simp), sum_sub_distrib]
  simp only [testAt, ↓reduceIte]
  rw [sub_eq_sub_iff_add_eq_add]
  norm_cast
  rw [Nat.add_comm _ ((L i).degree x)]

end LinearArboricity.Dense.Template
