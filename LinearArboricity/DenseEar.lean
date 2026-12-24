import LinearArboricity.DensePolygon

/-! Restore an ear of a polygon after triangulating the smaller one. -/

open scoped Classical
open Finset

namespace LinearArboricity.Dense.Template.Polygon

variable {E : Type*} {π : Equiv.Perm E} {x y z u v : E} {A : Finset (Finset E)}

def Neighbors (π : Equiv.Perm E) (x y z : E) : Prop :=
  (π x = y ∧ π.symm x = z) ∨ (π x = z ∧ π.symm x = y)

lemma Neighbors.symm (h : Neighbors π x y z) : Neighbors π x z y := Or.symm h

lemma Neighbors.cuts (h : Neighbors π x y z) :
    cut π x y = z ∨ cut π x z = y := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact .inr (cut_prev _ _)
  · exact .inl (cut_prev _ _)

lemma Neighbors.corner (h : Neighbors π x y z) :
    border π x v = (if y = v then 1 else 0) + (if z = v then 1 else 0) := by
  rw [border_at]
  rcases h with ⟨h, h'⟩ | ⟨h, h'⟩ <;> rw [h, h']
  omega

lemma Neighbors.outside (h : Neighbors π x y z) (hu : u ≠ x) (hv : v ≠ x) (hn : u ≠ v) :
    border (cut π x) u v = border π u v +
      if u ∈ ({x, y, z} : Finset E) ∧ v ∈ ({x, y, z} : Finset E) then 1 else 0 := by
  rw [border_cut hu hv]
  have hs : (if y = u ∧ z = v then 1 else 0 : ℕ) + (if y = v ∧ z = u then 1 else 0) =
      (if u ∈ ({x, y, z} : Finset E) ∧ v ∈ ({x, y, z} : Finset E) then 1 else 0) := by
    simp only [mem_insert, mem_singleton, hu, hv, false_or]
    split_ifs <;> first | omega | grind
  rw [← hs]
  rcases h with ⟨h, h'⟩ | ⟨h, h'⟩ <;> rw [h, h']
  · simp only [and_comm (a := z = u), and_comm (a := z = v)]
    omega
  · omega

lemma Triangulates.restore_pair (h : Triangulates (cut π x) A) (he : π.symm x = π x) :
    Triangulates π A := by
  refine ⟨h.triangles, fun t ht u hu => cut_active (h.active _ ht _ hu), h.few, ?_⟩
  have hc (v) :
      border π x v + (common A x v).card = 0 ∨ border π x v + (common A x v).card = 2 := by
    simp only [common, h.none (cut_corner _ _), filter_empty, card_empty, add_zero, border_at, he]
    split <;> simp
  intro u v hn
  by_cases hu : u = x
  · subst u
    exact hc v
  by_cases hv : v = x
  · subst v
    rw [border_symm, common_symm]
    exact hc u
  rw [← (cut_pair he).2 u v hn hu hv]
  exact h.twice u v hn

lemma restore_ear (h : Triangulates (cut π x) A) (hb : Neighbors π x y z)
    (hx : π x ≠ x) (hyz : y ≠ z) (hy : (faces A y).card ≤ 1) (hz : (faces A z).card ≤ 2) :
    ∃ B, Triangulates π B ∧ (faces B x).card ≤ 1 ∧ (faces B y).card ≤ 2 := by
  have hp : π.symm x ≠ x := fun h => hx (π.symm_apply_eq.mp h).symm
  have hxy : x ≠ y := by rcases hb with ⟨rfl,_⟩ | ⟨_,rfl⟩; exact hx.symm; exact hp.symm
  have hxz : x ≠ z := by rcases hb with ⟨_,rfl⟩ | ⟨rfl,_⟩; exact hp.symm; exact hx.symm
  let t : Finset E := {x, y, z}
  have ht : t ∉ A := fun ht => h.active t ht x (mem_insert_self _ _) (cut_corner _ _)
  have he : faces A x = ∅ := h.none (cut_corner _ _)
  have hnew (v) (hv : x ≠ v) :
      border π x v + (common (insert t A) x v).card = 0 ∨
      border π x v + (common (insert t A) x v).card = 2 := by
    rw [common_insert ht, hb.corner]
    simp only [common, he, filter_empty, card_empty, zero_add, t, mem_insert, mem_singleton,
      true_or, true_and, hv.symm, false_or]
    split_ifs <;> first | omega | grind
  refine ⟨insert t A, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro a ha
    rcases mem_insert.mp ha with rfl | ha
    · simp [t, hxy, hxz, hyz]
    · exact h.triangles _ ha
  · intro a ha u hu
    rcases mem_insert.mp ha with rfl | ha
    · have hnot (v) (hh : π x = v ∨ π.symm x = v) : π v ≠ v := by
        rintro h
        rcases hh with rfl | rfl
        · exact hx (π.injective h)
        · rw [Equiv.apply_symm_apply] at h
          exact hp h.symm
      simp only [t, mem_insert, mem_singleton] at hu
      rcases hu with rfl | rfl | rfl
      · exact hx
      · exact hnot _ (hb.imp And.left And.right)
      · exact hnot _ (hb.imp And.right And.left |>.symm)
    · exact cut_active (h.active _ ha _ hu)
  · intro u
    rw [faces_insert ht]
    split
    · rename_i hu
      simp only [t, mem_insert, mem_singleton] at hu
      rcases hu with rfl | rfl | rfl
      · simp [he]
      · omega
      · omega
    · exact h.few _
  · intro u v hn
    by_cases hu : u = x
    · subst u
      exact hnew _ hn
    by_cases hv : v = x
    · subst v
      rw [border_symm, common_symm]
      exact hnew _ hn.symm
    rw [common_insert ht]
    have hh := h.twice u v hn
    rw [hb.outside hu hv hn] at hh
    unfold t
    omega
  · rw [faces_insert ht, he, card_empty]
    split <;> decide
  · rw [faces_insert ht]
    split <;> omega

end LinearArboricity.Dense.Template.Polygon
