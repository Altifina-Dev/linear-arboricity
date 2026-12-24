import LinearArboricity.CutTransferPair
import LinearArboricity.PoolOutput

/-! The array of a pool in §9 recovers its normalized degrees and cut sizes. -/

open Finset SimpleGraph Real
open scoped Classical

namespace LinearArboricity.Cut

open Body

variable {V : Type*} [Fintype V] {J Q : SimpleGraph V} {X Y : Finset V} {p : V → ℝ} {t : ℝ}

noncomputable def panel (X : Finset V) (p : V → ℝ) (hp : ∀ v ∈ X, 0 < p v) : Side X X :=
  ⟨id, fun v ↦ p v.val, fun v ↦ hp v v.property⟩

noncomputable def array (Q : SimpleGraph V) (X Y : Finset V) (p : V → ℝ) (t : ℝ)
    (u : X) (v : Y) : ℝ := if Q.Adj u.val v.val then 1 / (t * p u * p v) else 0

omit [Fintype V] in
theorem panel_total (hp : ∀ v ∈ X, 0 < p v) (T : Finset X) :
    total (panel X p hp) T = ∑ v ∈ T.image Subtype.val, p v := by
  rw [sum_image Subtype.val_injective.injOn]
  rfl

omit [Fintype V] in
theorem panel_grouped (hp : ∀ v ∈ X, 0 < p v) (u : X) :
    grouped (panel X p hp) univ u = p u := by
  rw [grouped, sum_filter, sum_eq_single u]
  · simp [panel]
  · intro v _ hv
    simp [panel, hv]
  · exact fun h ↦ False.elim (h (mem_univ _))

omit [Fintype V] in
theorem array_swap (Q : SimpleGraph V) (X Y : Finset V) (p : V → ℝ) (t : ℝ) :
    transpose (array Q X Y p t) = array Q Y X p t := by
  ext u v
  simp [transpose, array, adj_comm, mul_right_comm]

theorem array_level (Q : SimpleGraph V) (hp : ∀ v ∈ X, 0 < p v)
    (hq : ∀ v ∈ Y, 0 < p v) (ht : 0 < t) (u : X) (S : Finset Y) :
    level (array Q X Y p t) (panel Y p hq) S u =
      degIn Q (S.image Subtype.val) u / (t * p u) := by
  rw [degIn_as_sum, sum_image Subtype.val_injective.injOn, Nat.cast_sum, Body.sum_div]
  refine sum_congr rfl fun v _ ↦ ?_
  have h₁ := hp u u.property
  have h₂ := hq v v.property
  simp only [panel, id_eq, array, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  rw [show Q.Adj v u ↔ Q.Adj u v from Q.adj_comm _ _]
  split
  · field_simp
  · simp

theorem array_rect (Q : SimpleGraph V) (hp : ∀ v ∈ X, 0 < p v)
    (hq : ∀ v ∈ Y, 0 < p v) (ht : 0 < t) (T : Finset X) (S : Finset Y) :
    rect (array Q X Y p t) (panel X p hp) (panel Y p hq) T S =
      between Q (T.image Subtype.val) (S.image Subtype.val) / t := by
  rw [between, sum_image Subtype.val_injective.injOn, Nat.cast_sum, Body.sum_div]
  refine sum_congr rfl fun u _ ↦ ?_
  change p u * level _ _ _ u = _
  rw [array_level Q hp hq ht]
  have h := hp u u.property
  field_simp

omit [Fintype V] in
theorem project_subset (T : Finset X) : T.image Subtype.val ⊆ X := by
  rintro _ h
  obtain ⟨u, _, rfl⟩ := mem_image.mp h
  exact u.property

omit [Fintype V] in
theorem project_union (T : Finset X) :
    T.image Subtype.val ∪ Tᶜ.image Subtype.val = X := by
  rw [← image_union, union_compl]
  ext u
  simp

omit [Fintype V] in
theorem project_disjoint (T : Finset X) :
    Disjoint (T.image Subtype.val) (Tᶜ.image Subtype.val) := by
  refine disjoint_left.mpr fun _ hu hv ↦ ?_
  obtain ⟨u, hu', rfl⟩ := mem_image.mp hu
  obtain ⟨v, hv, he⟩ := mem_image.mp hv
  exact (mem_compl.mp hv) ((Subtype.val_injective he).symm ▸ hu')

omit [Fintype V] in
theorem projected_parts (h : Disjoint X Y) (T : Finset X) (S : Finset Y) :
    Disjoint (T.image Subtype.val ∪ S.image Subtype.val)
      (Tᶜ.image Subtype.val ∪ Sᶜ.image Subtype.val) ∧
    T.image Subtype.val ∪ S.image Subtype.val ∪ (Tᶜ.image Subtype.val ∪ Sᶜ.image Subtype.val) =
      X ∪ Y := by
  constructor
  · rw [disjoint_union_left, disjoint_union_right, disjoint_union_right]
    exact ⟨⟨project_disjoint _, h.mono (project_subset _) (project_subset _)⟩,
      h.symm.mono (project_subset _) (project_subset _), project_disjoint _⟩
  · rw [union_union_union_comm, project_union, project_union]

theorem across_parts (hq : Q ≤ J) (hs : Sides J X) (h : Disjoint X Y)
    (hu : X ∪ Y = verts J) (T : Finset X) (S : Finset Y) :
    cutSize Q (T.image Subtype.val ∪ S.image Subtype.val) =
      between Q (T.image Subtype.val) (Sᶜ.image Subtype.val) +
      between Q (Tᶜ.image Subtype.val) (S.image Subtype.val) := by
  obtain ⟨hd, he⟩ := projected_parts h T S
  rw [Pool.cut_in_subgraph hq hd (he.trans hu), between_comm Q (Tᶜ.image _)]
  unfold between
  rw [sum_union (h.mono (project_subset _) (project_subset _))]
  refine congrArg₂ (· + ·) (sum_congr rfl fun u hu ↦ ?_) (sum_congr rfl fun v hv ↦ ?_)
  · unfold degIn
    congr 1
    ext z
    simp only [mem_inter, mem_neighborFinset, mem_union]
    exact ⟨fun hz ↦ ⟨hz.1, hz.2.resolve_left (fun hx ↦
      (hs _ _ (hq hz.1)).mp (project_subset T hu) (project_subset _ hx))⟩,
      fun hz ↦ ⟨hz.1, Or.inr hz.2⟩⟩
  · unfold degIn
    congr 1
    ext z
    simp only [mem_inter, mem_neighborFinset, mem_union]
    exact ⟨fun hz ↦ ⟨hz.1, hz.2.resolve_right (fun hy ↦
      disjoint_right.mp h (project_subset S hv) ((hs _ _ (hq hz.1)).mpr
        (disjoint_right.mp h (project_subset _ hy))))⟩,
      fun hz ↦ ⟨hz.1, Or.inl hz.2⟩⟩

end LinearArboricity.Cut
