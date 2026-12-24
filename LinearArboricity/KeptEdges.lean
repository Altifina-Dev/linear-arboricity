import LinearArboricity.Space

/-! Edges left for the second correction are precisely the flexible
real edges that did not enter the receiver. -/

open Finset Real SimpleGraph
open scoped Classical

namespace LinearArboricity.Splitting
open Diffusion Potential Scale

universe u

variable {V C : Type u} [Fintype V] [Fintype C] {G H : SimpleGraph V}
    {D K : ℕ} {a : V → V → ℕ} {E : Finset (Sym2 V)}
    {x y v : V} {e : Sym2 V}

variable {F : SimpleGraph C} {ι : C → V} {X : Finset V} {n : C → ℝ} {i j : C}

variable {P : Finset (Sym2 V)} {B : Finset ↥P} {z u : Sym2 V → Bool}
    {α : ℝ} {w : C → ℝ} {f : Sym2 V → ℝ}

noncomputable def kept (F : SimpleGraph C) (ι : C → V) (z : Sym2 V → Bool)
    (B : Finset ↥P) := after (selected F (edge ι) z) (label F (edge ι) P) B

omit [Fintype V] [Fintype C] in
theorem label_moved (he : F.Adj i j) :
    moved B (label F (edge ι) P i j) ↔ edge ι i j ∈ B.image Subtype.val := by
  constructor
  · rintro ⟨e,he',hh⟩
    exact mem_image.mpr ⟨e,he',(label_name hh).2.symm⟩
  · intro hm
    obtain ⟨e,he',eq⟩ := mem_image.mp hm
    refine ⟨e,he',?_⟩
    unfold label
    rw [if_pos he,dif_pos (show edge ι i j ∈ P from eq ▸ e.property)]
    exact congrArg some (Subtype.ext eq.symm)

omit [Fintype V] [Fintype C] in
theorem kept_adj :
    (kept F ι z B).Adj i j ↔ F.Adj i j ∧ z (edge ι i j) ∧ edge ι i j ∉ B.image Subtype.val := by
  have hh : edge ι j i = edge ι i j := Sym2.eq_swap
  constructor
  · intro h
    exact ⟨h.1.1,h.1.2.1,fun hm => h.2.1 ((label_moved h.1.1).mpr hm)⟩
  · rintro ⟨he,hz,hm⟩
    exact ⟨⟨he,hz,hh.symm ▸ hz⟩,fun h => hm ((label_moved he).mp h),
      fun h => hm (hh ▸ (label_moved he.symm).mp h)⟩

omit [Fintype V] in
theorem kept_set (F : SimpleGraph C) (ι : C → V) (z : Sym2 V → Bool)
    (B : Finset ↥P) (i : C) :
    atCopy (kept F ι z B) ι i =
      (atCopy F ι i \ B.image Subtype.val).filter (fun e => z e = true) := by
  ext e
  constructor
  · intro hm
    obtain ⟨j,hj,rfl⟩ := at_copy hm
    obtain ⟨he,hz,hb⟩ := kept_adj.mp ((mem_neighborFinset _ _ _).mp hj)
    exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_image.mpr
      ⟨j,(mem_neighborFinset _ _ _).mpr he,rfl⟩,hb⟩,hz⟩
  · intro hm
    obtain ⟨hh,hz⟩ := mem_filter.mp hm
    obtain ⟨he,hb⟩ := mem_sdiff.mp hh
    obtain ⟨j,hj,rfl⟩ := at_copy he
    exact mem_image.mpr ⟨j,(mem_neighborFinset _ _ _).mpr (kept_adj.mpr
      ⟨(mem_neighborFinset _ _ _).mp hj,hz,hb⟩),rfl⟩

end LinearArboricity.Splitting
