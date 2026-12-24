import LinearArboricity.Local
import LinearArboricity.ClusterCounts

/-!
# Compressing two neighborhoods in §2.3 of v44

A switch at a vertex w exchanges its incidences with u and v. Apply the same
switches to every color to transfer a partition. Compression makes all single
incidences point to u. Reversing it gives freedom to switch at common neighbors.
-/

open scoped Classical
open Finset

namespace LinearArboricity

universe u

variable {V : Type u} {G H K : SimpleGraph V} {u v w : V} {P : V → Prop}

/-- At vertices satisfying P, exchange the ends u and v of incident edges.
When P excludes u and v this operation leaves their mutual edge unchanged. -/
def switched (G : SimpleGraph V) (u v : V) (P : V → Prop) : SimpleGraph V where
  Adj x y := G.Adj (if P y then Equiv.swap u v x else x)
    (if P x then Equiv.swap u v y else y)
  symm _ _ h := h.symm
  loopless _ h := h.ne rfl

theorem switched_symm (G : SimpleGraph V) (u v : V) (P : V → Prop) :
    switched G u v P = switched G v u P := by
  ext x y
  simp [switched, Equiv.swap_comm u v]

theorem switched_adj_left (hu : ¬ P u) (w : V) :
    (switched G u v P).Adj u w ↔ if P w then G.Adj v w else G.Adj u w := by
  by_cases hw : P w <;> simp [switched, hu, hw]

theorem switched_adj_right (hv : ¬ P v) (w : V) :
    (switched G u v P).Adj v w ↔ if P w then G.Adj u w else G.Adj v w := by
  rw [switched_symm, switched_adj_left hv]

theorem switched_adj_outside (hwu : w ≠ u) (hwv : w ≠ v) (x : V) :
    (switched G u v P).Adj w x ↔ G.Adj w (if P w then Equiv.swap u v x else x) := by
  simp [switched, Equiv.swap_apply_of_ne_of_ne hwu hwv]

theorem switched_adj_both {x : V} (hwu : w ≠ u) (hwv : w ≠ v)
    (hxu : x ≠ u) (hxv : x ≠ v) :
    (switched G u v P).Adj w x ↔ G.Adj w x := by
  simp [switched_adj_outside hwu hwv, Equiv.swap_apply_of_ne_of_ne hxu hxv]

def compress (G : SimpleGraph V) (u v : V) : SimpleGraph V :=
  switched G u v (fun z ↦ G.Adj v z ∧ ¬ G.Adj u z)

theorem compress_adj_left (hn : ¬ G.Adj u v) (w : V) :
    (compress G u v).Adj u w ↔ G.Adj u w ∨ G.Adj v w := by
  have hu : ¬ (G.Adj v u ∧ ¬ G.Adj u u) := fun h ↦ hn h.1.symm
  rw [compress, switched_adj_left (P := fun z ↦ G.Adj v z ∧ ¬ G.Adj u z) (u := u) hu]
  split <;> tauto

theorem compress_adj_right (G : SimpleGraph V) (u v w : V) :
    (compress G u v).Adj v w ↔ G.Adj u w ∧ G.Adj v w := by
  have hv : ¬ (G.Adj v v ∧ ¬ G.Adj u v) := fun h ↦ h.1.ne rfl
  rw [compress, switched_adj_right (P := fun z ↦ G.Adj v z ∧ ¬ G.Adj u z) (v := v) hv]
  split <;> tauto

variable [Fintype V] {I J : Finset V} {q : ℕ} {F : Fin q → SimpleGraph V}

/-- With all outside edges fixed, preserving outside degrees is equivalent
to preserving the number of edges from each outside vertex to I. -/
structure AgreesOutside (I : Finset V) (G H : SimpleGraph V) : Prop where
  adj : ∀ x ∉ I, ∀ y ∉ I, G.Adj x y ↔ H.Adj x y
  degree : ∀ x ∉ I, G.degree x = H.degree x

theorem AgreesOutside.degIn_eq (h : AgreesOutside I G H) {x : V} (hx : x ∉ I) :
    degIn G I x = degIn H I x := by
  have heq : G.neighborFinset x \ I = H.neighborFinset x \ I := by
    ext y
    by_cases hy : y ∈ I
    · simp [hy]
    · simp [hy, h.adj x hx y hy]
  have hg := degIn_add_out G I x
  rw [heq, h.degree x hx, ← degIn_add_out H I x] at hg
  exact Nat.add_right_cancel hg

theorem AgreesOutside.mono (h : AgreesOutside I G H) (hij : I ⊆ J) :
    AgreesOutside J G H :=
  ⟨fun x hx y hy ↦ h.adj x (mt (@hij x) hx) y (mt (@hij y) hy),
    fun x hx ↦ h.degree x (mt (@hij x) hx)⟩

theorem AgreesOutside.refl (I : Finset V) (G : SimpleGraph V) : AgreesOutside I G G :=
  ⟨fun _ _ _ _ ↦ Iff.rfl, fun _ _ ↦ rfl⟩

theorem AgreesOutside.trans (h : AgreesOutside I G H) (h' : AgreesOutside I H K) :
    AgreesOutside I G K :=
  ⟨fun x hx y hy ↦ (h.adj x hx y hy).trans (h'.adj x hx y hy),
    fun x hx ↦ (h.degree x hx).trans (h'.degree x hx)⟩

theorem switched_degree_outside (hwu : w ≠ u) (hwv : w ≠ v) :
    (switched G u v P).degree w = G.degree w := by
  by_cases hw : P w
  · have heq : (switched G u v P).neighborFinset w =
        (G.neighborFinset w).map (Equiv.swap u v).toEmbedding := by
      ext x
      simp [switched_adj_outside hwu hwv, hw]
    rw [← SimpleGraph.card_neighborFinset_eq_degree, heq, card_map,
      SimpleGraph.card_neighborFinset_eq_degree]
  · have heq : (switched G u v P).neighborFinset w = G.neighborFinset w := by
      ext x
      simp [switched_adj_outside hwu hwv, hw]
    exact congrArg Finset.card heq

theorem switched_agrees (G : SimpleGraph V) (u v : V) (P : V → Prop) :
    AgreesOutside {u, v} (switched G u v P) G := by
  constructor
  · intro x hx y hy
    simp only [mem_insert, mem_singleton, not_or] at hx hy
    exact switched_adj_both hx.1 hx.2 hy.1 hy.2
  · intro x hx
    simp only [mem_insert, mem_singleton, not_or] at hx
    exact switched_degree_outside hx.1 hx.2

theorem compress_neighbors_left (hn : ¬ G.Adj u v) :
    (compress G u v).neighborFinset u = G.neighborFinset u ∪ G.neighborFinset v := by
  ext w
  simp [compress_adj_left hn]

theorem compress_neighbors_right (G : SimpleGraph V) (u v : V) :
    (compress G u v).neighborFinset v = G.neighborFinset u ∩ G.neighborFinset v := by
  ext w
  simp [compress_adj_right]

theorem Partitions.switched (h : Partitions G F) (u v : V) (P : V → Prop)
    (hlin : ∀ i, IsLinearForest (switched (F i) u v P)) :
    Partitions (switched G u v P) (fun i ↦ switched (F i) u v P) :=
  ⟨hlin, fun i _ _ he ↦ h.2.1 i he, fun _ _ ↦ h.2.2 _ _⟩

omit [Fintype V] in
/-- Only the neighbors exclusive to one of the two vertices prescribe a
switch. At a common neighbor either decision produces the right graph. -/
theorem switched_compress (hn : ¬ G.Adj u v) (hu : ¬ P u) (hv : ¬ P v)
    (hl : ∀ w, G.Adj u w → ¬ G.Adj v w → ¬ P w)
    (hr : ∀ w, G.Adj v w → ¬ G.Adj u w → P w) :
    switched (compress G u v) u v P = G := by
  have left (w : V) :
      (switched (compress G u v) u v P).Adj u w ↔ G.Adj u w := by
    rw [switched_adj_left hu, compress_adj_right, compress_adj_left hn]
    specialize hl w
    specialize hr w
    split <;> tauto
  have right (w : V) :
      (switched (compress G u v) u v P).Adj v w ↔ G.Adj v w := by
    rw [switched_adj_right hv, compress_adj_right, compress_adj_left hn]
    specialize hl w
    specialize hr w
    split <;> tauto
  ext x y
  by_cases hx : x = u
  · exact hx ▸ left y
  by_cases hx' : x = v
  · exact hx' ▸ right y
  by_cases hy : y = u
  · rw [hy, SimpleGraph.adj_comm, left, SimpleGraph.adj_comm]
  by_cases hy' : y = v
  · rw [hy', SimpleGraph.adj_comm, right, SimpleGraph.adj_comm]
  rw [switched_adj_both hx hx' hy hy', compress, switched_adj_both hx hx' hy hy']

end LinearArboricity
