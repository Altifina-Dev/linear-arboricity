import LinearArboricity.FullSocket

/-! Once distinct classes have been separated, only the total number
of vacancies at each vertex matters. -/

open Finset
open scoped Classical

namespace LinearArboricity.Sockets
open Balance

universe u v w

variable {V : Type u} {I : Type v} {J : Type w} {s : Spec V}
    {S T : Bag V} {R : I → Bag V} {Y : J → Bag V}

theorem Separate.sub (h : Separate s S) (ht : T ⊆ S) : Separate s T :=
  fun c => (card_le_card (filter_subset_filter _ ht)).trans (h c)

theorem Distribution.reindex (h : Distribution S R) (e : J ≃ I) :
    Distribution S (R ∘ e) := by
  refine ⟨fun j => h.sub _,?_⟩
  intro t ht
  obtain ⟨i,hi,hu⟩ := h.once t ht
  exact ⟨e.symm i,by simpa using hi,fun j hj => e.injective (by simpa using hu (e j) hj)⟩

theorem Distribution.map (h : Distribution S R) {Y : I → J → Bag V}
    (hy : ∀ i, Distribution (R i) (Y i)) :
    Distribution S (fun p : I × J => Y p.1 p.2) := by
  refine ⟨fun p => ((hy p.1).sub p.2).trans (h.sub p.1),?_⟩
  intro t ht
  obtain ⟨i,hi,hu⟩ := h.once t ht
  obtain ⟨j,hj,hv⟩ := (hy i).once t hi
  refine ⟨(i,j),hj,?_⟩
  rintro ⟨x,y⟩ hz
  obtain rfl := hu x ((hy x).sub y hz)
  exact Prod.ext rfl (hv y hz)

theorem distribute (S : Bag V) (b : Dir V) : Distribution S (piece S b) := by
  refine ⟨fun _ => filter_subset _ _,fun e he =>
    ⟨b e,mem_filter.mpr ⟨he,rfl⟩,fun i hi => (mem_filter.mp hi).2.symm⟩⟩

theorem fill [Fintype I] {f : I → V → ℕ} (hs : Separate s S)
    (h : ∀ v, (row s S v).card ≤ ∑ i, f i v) :
    ∃ R : I → Bag V, Distribution S R ∧ (∀ i, Separate s (R i)) ∧
      ∀ i v, (row s (R i) v).card ≤ f i v := by
  have he (v) : Nonempty (↥(row s S v) ↪ Σ i, Fin (f i v)) := by
    apply Function.Embedding.nonempty_of_card_le
    simpa [Fintype.card_sigma] using h v
  let g v := Classical.choice (he v)
  let R (i : I) := S.filter fun e => ∃ h : e ∈ row s S (s.site e),
    (g _ ⟨e,h⟩).1 = i
  have hr (i : I) : R i ⊆ S := filter_subset _ _
  refine ⟨R,⟨hr,?_⟩,fun i => hs.sub (hr i),?_⟩
  · intro e he
    have hh : e ∈ row s S (s.site e) := mem_filter.mpr ⟨he,rfl⟩
    refine ⟨(g _ ⟨e,hh⟩).1,mem_filter.mpr ⟨he,hh,rfl⟩,?_⟩
    intro i hi
    obtain ⟨h',hx⟩ := (mem_filter.mp hi).2
    exact hx.symm
  · intro i v
    let W := row s (R i) v
    have hu : W ⊆ row s S v := filter_subset_filter _ (hr i)
    let w : ↥W → Σ j, Fin (f j v) := fun e => g _ ⟨e,hu e.property⟩
    have hw (e : ↥W) : (w e).1 = i := by
      rcases e with ⟨e,h⟩
      obtain ⟨hh,rfl⟩ := mem_filter.mp h
      obtain ⟨h',hx⟩ := (mem_filter.mp hh).2
      exact hx
    have ht : Function.Injective w := by
      intro e e' hh
      exact Subtype.ext (congrArg (fun t : ↥(row s S v) => t.val) ((g v).injective hh))
    let l : ↥W → Fin (f i v) := fun e => Fin.cast (congrArg (fun j => f j v) (hw e)) (w e).2
    have hl (e : ↥W) : w e = ⟨i,l e⟩ := by
      apply Sigma.ext (hw e)
      exact (Fin.heq_ext_iff (congrArg (fun j => f j v) (hw e))).mpr rfl
    have hi : Function.Injective l := by
      intro e e' h
      apply ht
      rw [hl e,hl e',h]
    simpa [W] using Fintype.card_le_of_injective l hi

end LinearArboricity.Sockets
