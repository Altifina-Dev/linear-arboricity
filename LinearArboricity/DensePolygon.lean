import LinearArboricity.DenseCycleForm

/-! Ear removal for the polygons in §5.3. A permutation describes their
oriented sides, with fixed points omitted. Two opposite sides can run
between the same two corners. -/

open scoped Classical
open Finset

namespace LinearArboricity.Dense.Template.Polygon

variable {E : Type*}

noncomputable def border (π : Equiv.Perm E) (x y : E) : ℕ :=
  (if π x = y then 1 else 0) + (if π y = x then 1 else 0)

noncomputable def cut (π : Equiv.Perm E) (x : E) : Equiv.Perm E :=
  π.trans (Equiv.swap x (π x))

variable {π : Equiv.Perm E} {x y z u v : E}

@[simp] lemma cut_corner (π : Equiv.Perm E) (x : E) : cut π x x = x := by simp [cut]

lemma cut_prev (π : Equiv.Perm E) (x : E) : cut π x (π.symm x) = π x := by simp [cut]

lemma cut_other (hx : u ≠ x) (hu : π u ≠ x) : cut π x u = π u := by
  exact Equiv.swap_apply_of_ne_of_ne hu (π.injective.ne hx)

lemma cut_active (h : cut π x u ≠ u) : π u ≠ u := by
  intro hu
  by_cases hx : u = x
  · subst u
    exact h (cut_corner _ _)
  · exact h ((cut_other hx (show π u ≠ x by rw [hu]; exact hx)).trans hu)

lemma cut_lt [Fintype E] (hx : π x ≠ x) :
    (univ.filter fun u => cut π x u ≠ u).card < (univ.filter fun u => π u ≠ u).card := by
  apply card_lt_card
  refine ⟨fun u hu => mem_filter.mpr ⟨mem_univ _, cut_active (mem_filter.mp hu).2⟩, ?_⟩
  intro hsub
  exact (mem_filter.mp (hsub (mem_filter.mpr ⟨mem_univ _, hx⟩))).2 (cut_corner π x)

lemma border_symm (π : Equiv.Perm E) (u v : E) : border π u v = border π v u := by
  unfold border
  omega

lemma border_of_fixed (hu : π u = u) (hne : u ≠ v) : border π u v = 0 := by
  have hn : π v ≠ u := fun h => hne (π.injective (hu.trans h.symm))
  simp [border, hu, hne, hn]

lemma border_at (π : Equiv.Perm E) (x v : E) :
    border π x v = (if π x = v then 1 else 0) + (if π.symm x = v then 1 else 0) := by
  have he : π v = x ↔ π.symm x = v := by rw [π.symm_apply_eq, eq_comm]
  simp only [border, he]

lemma border_cut (hu : u ≠ x) (hv : v ≠ x) :
    border (cut π x) u v = border π u v +
      (if π.symm x = u ∧ π x = v then 1 else 0) +
      (if π.symm x = v ∧ π x = u then 1 else 0) := by
  have he (u v : E) (hu : u ≠ x) (hv : v ≠ x) :
      (if cut π x u = v then 1 else 0 : ℕ) = (if π u = v then 1 else 0) +
      (if π.symm x = u ∧ π x = v then 1 else 0) := by
    by_cases h : π.symm x = u
    · subst u
      rw [cut_prev, Equiv.apply_symm_apply]
      simp [Ne.symm hv]
    · have h' : π u ≠ x := fun he => h (π.symm_apply_eq.mpr he.symm)
      simp [cut_other hu h', h]
  rw [border, border, he _ _ hu hv, he _ _ hv hu]
  omega

lemma cut_pair (h : π.symm x = π x) :
    cut π x (π x) = π x ∧ ∀ u v, u ≠ v → u ≠ x → v ≠ x →
      border (cut π x) u v = border π u v := by
  refine ⟨by simpa only [h] using cut_prev π x, ?_⟩
  intro u v huv hu hv
  rw [border_cut hu hv, h]
  have hno : ¬ (π x = u ∧ π x = v) := fun he => huv (he.1.symm.trans he.2)
  have hno' : ¬ (π x = v ∧ π x = u) := fun he => huv (he.2.symm.trans he.1)
  simp [hno, hno']

noncomputable def faces (A : Finset (Finset E)) (x : E) := A.filter fun t => x ∈ t

noncomputable def common (A : Finset (Finset E)) (x y : E) := (faces A x).filter fun t => y ∈ t

structure Triangulates (π : Equiv.Perm E) (A : Finset (Finset E)) : Prop where
  triangles : ∀ t ∈ A, t.card = 3
  active : ∀ t ∈ A, ∀ u ∈ t, π u ≠ u
  few : ∀ u, (faces A u).card ≤ 3
  twice : ∀ u v, u ≠ v → border π u v + (common A u v).card = 0 ∨
    border π u v + (common A u v).card = 2

variable {A : Finset (Finset E)}

lemma Triangulates.none (h : Triangulates π A) (hx : π x = x) : faces A x = ∅ := by
  ext t
  exact iff_of_false (fun ht => h.active t (mem_filter.mp ht).1 x (mem_filter.mp ht).2 hx)
    (notMem_empty _)

lemma common_symm (A : Finset (Finset E)) (u v : E) : common A u v = common A v u := by
  simp [common, faces, filter_filter, and_comm]

lemma faces_insert {t : Finset E} (ht : t ∉ A) (x : E) :
    (faces (insert t A) x).card = (faces A x).card + if x ∈ t then 1 else 0 := by
  by_cases hx : x ∈ t <;> simp [faces, filter_insert, hx, ht]

lemma common_insert {t : Finset E} (ht : t ∉ A) (x y : E) :
    (common (insert t A) x y).card = (common A x y).card + if x ∈ t ∧ y ∈ t then 1 else 0 := by
  unfold common faces
  rw [filter_filter, filter_filter, filter_insert]
  split <;> simp [*]

end LinearArboricity.Dense.Template.Polygon
