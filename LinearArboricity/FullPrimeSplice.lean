import LinearArboricity.FullPrimeFraction

/-! A socket in a kept color remains there. Every other socket
participates in the second procedure exactly once. -/

open Finset SimpleGraph Real
open scoped Classical

namespace LinearArboricity.Payment.Prime.Marked

open Splitting Potential Scale Terminal Sockets

universe u

variable {V : Type u} [Fintype V] {I : Type u} [Fintype I] {d p k r l m n : ℕ}
    {G H L M T U : SimpleGraph V} {X Y : Finset V}
    {A : Finset (Finset V)} {a : V → V → ℕ}
    {μ : I → V → ℝ} {N : I → ℝ} {K η s : ℝ} {o : V → V → Bool}
    {σ : Spec V} {S : Bag V} {w z : Dir V}

variable {E : SimpleGraph V} {t : ℕ} {R : Fin k → Bag V} {Q : Fin (2*k) → Bag V}

omit [Fintype V] in
lemma splice (e : Fin t ⊕ Fin l ≃ Fin k)
    (hR : Distribution (Balance.piece S z true) R) (hQ : Distribution (second S z R e) Q) :
    Distribution S (Sum.elim (fun i => R (e (.inl i))) Q) := by
  have ha (x) (i : Fin t) (hx : x ∈ R (e (.inl i))) : x ∉ second S z R e := by
    intro hy
    rcases mem_union.mp hy with h|h
    · have h₁ := (mem_filter.mp h).2
      have h₂ := (mem_filter.mp (hR.sub _ hx)).2
      simp [h₁] at h₂
    · obtain ⟨j,_,hj⟩ := mem_biUnion.mp h
      have he := e.injective ((hR.once x (hR.sub _ hx)).unique hx hj)
      exact Sum.inl_ne_inr he
  refine ⟨?_,?_⟩
  · rintro (i|j)
    · exact (hR.sub _).trans (filter_subset _ _)
    · exact (hQ.sub _).trans (second_sub hR e)
  intro x hx
  by_cases hy : x ∈ second S z R e
  · obtain ⟨j,hj,hunique⟩ := hQ.once x hy
    refine ⟨.inr j,hj,?_⟩
    rintro (i|i) hi
    · exact (ha x i hi hy).elim
    · exact congrArg Sum.inr (hunique i hi)
  have hz : z x = true := by
    cases he : z x
    · exact (hy (mem_union_left _ (mem_filter.mpr ⟨hx,he⟩))).elim
    · rfl
  have hx' : x ∈ Balance.piece S z true := mem_filter.mpr ⟨hx,hz⟩
  obtain ⟨j,hj,hunique⟩ := hR.once x hx'
  obtain ⟨i,rfl⟩ := e.surjective j
  rcases i with i|i
  · refine ⟨.inl i,hj,?_⟩
    rintro (a|a) h
    · exact congrArg Sum.inl (Sum.inl.inj (e.injective (hunique _ h)))
    · exact (hy (hQ.sub _ h)).elim
  · exact (hy (mem_union_right _ (mem_biUnion.mpr ⟨i,mem_univ _,hj⟩))).elim

lemma combine {F : Fin k → SimpleGraph V} {D : Fin (2*k) → SimpleGraph V}
    (e : Fin t ⊕ Fin l ≃ Fin k) (u : Fin t ⊕ Fin (2*k) ≃ Fin n)
    (hR : Sockets.Painted σ (Balance.piece S z true) F R)
    (hQ : Sockets.Painted σ (second S z R e) D Q) :
    Sockets.Painted σ S (Sum.elim (fun i => F (e (.inl i))) D ∘ u.symm)
      (Sum.elim (fun i => R (e (.inl i))) Q ∘ u.symm) := by
  refine ⟨(splice e hR.toDistribution hQ.toDistribution).reindex u.symm,?_,?_⟩
  · intro j
    simp only [Function.comp_apply]
    cases u.symm j with
    | inl a => exact hR.separate _
    | inr a => exact hQ.separate _
  · intro j
    simp only [Function.comp_apply]
    cases u.symm j with
    | inl a => exact hR.space _
    | inr a => exact hQ.space _

end LinearArboricity.Payment.Prime.Marked
