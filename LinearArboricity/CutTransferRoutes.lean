import LinearArboricity.CutTransferLong

/-! The finite path distribution and its marginal at a single intermediate vertex. -/

open Finset
open scoped Classical

namespace LinearArboricity.Cut

variable {U : Type*} {W : U → U → ℝ} {S T : Finset U} {A B : List (Finset U)}
    {p : List U} {x y z : U}

def consPair (U : Type*) : U × List U ↪ List U where
  toFun p := p.1 :: p.2
  inj' := by rintro ⟨x,p⟩ ⟨y,q⟩ h; simpa using h

noncomputable def routes : List (Finset U) → Finset (List U)
  | [] => {[]}
  | S :: A => (S ×ˢ routes A).map (consPair U)

theorem mem_routes : x :: p ∈ routes (S :: A) ↔ x ∈ S ∧ p ∈ routes A := by
  rw [routes]
  exact (mem_map' (consPair U) (a := (x,p))).trans mem_product

theorem route_sum (S : Finset U) (A : List (Finset U)) (f : List U → ℝ) :
    ∑ p ∈ routes (S :: A), f p = ∑ u ∈ S, ∑ q ∈ routes A, f (u :: q) := by
  rw [routes, sum_map, sum_product]
  rfl

theorem route_vertex (hp : p ∈ routes A) (hz : z ∈ p) : ∃ T ∈ A, z ∈ T := by
  induction A generalizing p with
  | nil =>
    simp [routes] at hp
    simp [hp] at hz
  | cons S A ih =>
    rw [routes] at hp
    obtain ⟨⟨u,q⟩, h, rfl⟩ := mem_map.mp hp
    obtain ⟨hu, hq⟩ := mem_product.mp h
    change z ∈ u :: q at hz
    rcases List.mem_cons.mp hz with rfl | hz
    · exact ⟨S, by simp, hu⟩
    obtain ⟨T, ht, hv⟩ := ih hq hz
    exact ⟨T, by simp [ht], hv⟩

theorem route_length (hp : p ∈ routes A) : p.length = A.length := by
  induction A generalizing p with
  | nil => simp [routes] at hp; simp [hp]
  | cons S A ih =>
    rw [routes] at hp
    obtain ⟨⟨u,q⟩, h, rfl⟩ := mem_map.mp hp
    exact congrArg Nat.succ (ih (mem_product.mp h).2)

theorem route_nodup (hp : p ∈ routes A) (ha : A.Pairwise Disjoint) : p.Nodup := by
  induction A generalizing p with
  | nil => simp [routes] at hp; simp [hp]
  | cons S A ih =>
    rw [routes] at hp
    obtain ⟨⟨u,q⟩, h, rfl⟩ := mem_map.mp hp
    obtain ⟨hu, hq⟩ := mem_product.mp h
    obtain ⟨hd, ha⟩ := List.pairwise_cons.mp ha
    change (u :: q).Nodup
    refine List.nodup_cons.mpr ⟨fun h ↦ ?_, ih hq ha⟩
    obtain ⟨T, ht, hv⟩ := route_vertex hq h
    exact disjoint_left.mp (hd T ht) hu hv

noncomputable def mass (W : U → U → ℝ) : U → U → List U → ℝ
  | x, y, [] => W x y
  | x, y, u :: p => W x u * mass W u y p

theorem mass_nonneg (hw : ∀ u v, 0 ≤ W u v) (x y : U) (p : List U) : 0 ≤ mass W x y p := by
  induction p generalizing x with
  | nil => exact hw _ _
  | cons u p ih => rw [mass]; exact mul_nonneg (hw _ _) (ih _)

theorem mass_sum (W : U → U → ℝ) (A : List (Finset U)) (x y : U) :
    ∑ p ∈ routes A, mass W x y p = links W A x y := by
  induction A generalizing x with
  | nil => simp [routes, mass, links]
  | cons S A ih =>
    rw [route_sum, links]
    simp only [mass, ← mul_sum, ih]

theorem mass_positive {E : U → U → Prop} (hedge : ∀ u v, 0 < W u v → E u v)
    (hw : ∀ u v, 0 ≤ W u v) (hp : 0 < mass W x y p) :
    (x :: (p ++ [y])).IsChain E := by
  induction p generalizing x with
  | nil => simpa using hedge x y hp
  | cons u p ih =>
    rw [mass] at hp
    have hu := hedge x u (pos_of_mul_pos_left hp (mass_nonneg hw _ _ _))
    exact List.isChain_cons_cons.mpr ⟨hu, ih (pos_of_mul_pos_right hp (hw _ _))⟩

end LinearArboricity.Cut
