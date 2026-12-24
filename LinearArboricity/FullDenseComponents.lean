import LinearArboricity.FullDensePaths

/-! The correspondence between prescribed unordered pairs and actual
nontrivial connected components is a bijection. -/

open Finset SimpleGraph
open scoped Classical

namespace LinearArboricity.FullDense

universe u

open Dense

variable {V : Type u} [Fintype V] {M : Finset (Sym2 V)} {F : SimpleGraph V}

theorem components (h : IsLinearForest F) (hp : Pairs M)
    (hd : ∀ x, F.degree x = 1 ↔ x ∈ ends M)
    (hr : ∀ x y, s(x,y) ∈ M → F.Reachable x y) :
    ∃ φ : ↥M ≃ Live F, ∀ e, ∃ x y, e.val = s(x,y) ∧ WholePath F x y (φ e).val := by
  have hex (e : ↥M) : ∃ x y, e.val = s(x,y) := Sym2.inductionOn e.val fun x y => ⟨x,y,rfl⟩
  choose x y hxy using hex
  have hm (e : ↥M) : s(x e,y e) ∈ M := hxy e ▸ e.property
  have hx (e) : F.degree (x e) = 1 := (hd _).mpr (in_ends.mpr ⟨_,hm e⟩)
  have hy (e) : F.degree (y e) = 1 :=
    (hd _).mpr (in_ends.mpr ⟨x e,by rw [Sym2.eq_swap]; exact hm e⟩)
  have hh (e) := hr _ _ (hm e)
  let f (e : ↥M) : Live F :=
    ⟨F.connectedComponentMk (x e),x e,rfl,by rw [hx]; decide⟩
  have hi : Function.Injective f := by
    intro e e' he
    have hu : F.Reachable (x e) (x e') := ConnectedComponent.exact (congrArg Subtype.val he)
    apply Subtype.ext
    rw [hxy e,hxy e']
    by_cases hne : x e' = x e
    · have hme := hm e'
      rw [hne] at hme ⊢
      rw [hp.unique (hm e) hme]
    have heq : x e' = y e := (other_endpoint h (hx e)).unique ⟨hne,hu,hx _⟩
      ⟨(hp.ne (hm e)).symm,hh _,hy _⟩
    have hme := hm e'
    rw [heq] at hme ⊢
    rw [Sym2.eq_swap,hp.unique (show s(y e,x e) ∈ M by
      rw [Sym2.eq_swap]; exact hm e) hme]
  have hs : Function.Surjective f := by
    intro c
    obtain ⟨v,hv,hv'⟩ := live_endpoint h c
    obtain ⟨w,hw⟩ := in_ends.mp ((hd v).mp hv')
    let e : ↥M := ⟨s(v,w),hw⟩
    refine ⟨e,Subtype.ext ?_⟩
    have he : x e ∈ s(v,w) := by
      change x e ∈ e.val
      rw [hxy]
      simp
    change F.connectedComponentMk (x e) = c.val
    rcases Sym2.mem_iff.mp he with he|he
    · rwa [he]
    rw [he,← hv]
    exact ConnectedComponent.sound (hr _ _ hw).symm
  exact ⟨Equiv.ofBijective f ⟨hi,hs⟩,fun e =>
    ⟨x e,y e,hxy e,path_for h (hx e) (hy e) (hp.ne (hm e)) (hh e)⟩⟩

end LinearArboricity.FullDense
