import LinearArboricity.EdgeWeight
import LinearArboricity.KeptEdges

/-! A flexible edge sent to the receiver leaves a stub at each end.
All assigned edges remain real. -/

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

noncomputable def live (F : SimpleGraph C) (ι : C → V) (B : Finset ↥P) (i : C) :=
  atCopy F ι i \ B.image Subtype.val

omit [Fintype V] in
theorem Projection.divide (h : Projection H E F ι)
    (hz : ∀ e ∈ E, e ∈ B.image Subtype.val → z e = true)
    (i : C) (g : Sym2 V → ℝ) :
    ∑ e ∈ live F ι B i, g e =
      (∑ e ∈ assigned (atCopy F ι) z i, g e) + ∑ e ∈ atCopy (kept F ι z B) ι i, g e := by
  have he : assigned (atCopy F ι) z i =
      (live F ι B i).filter (fun e => ¬ z e = true) := by
    ext e
    simp only [assigned,live,mem_filter,mem_sdiff,Bool.not_eq_true]
    constructor
    · rintro ⟨hm,hz'⟩
      refine ⟨⟨hm,fun hb => ?_⟩,hz'⟩
      obtain ⟨j,hj,rfl⟩ := at_copy hm
      have hh := hz _ (h.belongs i j ((mem_neighborFinset _ _ _).mp hj)) hb
      simp [hz'] at hh
    · exact fun ⟨⟨hm,_⟩,hh⟩ => ⟨hm,hh⟩
  rw [he,kept_set,add_comm]
  exact (sum_filter_add_sum_filter_not _ _ _).symm

omit [Fintype V] in
theorem Projection.sum_kept (h : Projection H E F ι) (i : C)
    (g : Sym2 V → ℝ) (B : Finset ↥P) (z : Sym2 V → Bool) :
    ∑ e ∈ atCopy (kept F ι z B) ι i, g e =
      ∑ j ∈ (kept F ι z B).neighborFinset i, g (edge ι i j) := by
  apply sum_image
  intro j hj k hk he
  exact h.inj (kept_adj.mp ((mem_neighborFinset _ _ _).mp hj)).1
    (kept_adj.mp ((mem_neighborFinset _ _ _).mp hk)).1 he

omit [Fintype V] in
theorem Projection.stubs (h : Projection H E F ι)
    (hz : ∀ e ∈ E, e ∈ B.image Subtype.val → z e = true)
    (i : C) (n : C → ℝ) :
    n i - (live F ι B i).card =
      flex n (atCopy F ι) z i - (kept F ι z B).degree i := by
  have he := h.divide hz i (fun _ => 1)
  rw [h.sum_kept] at he
  simp only [sum_const,nsmul_eq_mul,mul_one,card_neighborFinset_eq_degree] at he
  rw [he,flex]
  ring

end LinearArboricity.Splitting
