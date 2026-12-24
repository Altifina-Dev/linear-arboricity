import LinearArboricity.ChannelChild
import LinearArboricity.ChannelBounds

/-! Child bounds for the real edges of a simultaneous split.
The incidence tests on tags are independent of these deterministic
implications. -/

open Finset
open scoped Classical

namespace LinearArboricity.Channel
open Balance Splitting Signs

universe u

variable {V J I U C : Type u} [Fintype V] [Fintype J] [Fintype I] [Fintype U]
    [Fintype C]

variable (l : Labels U J I V) (a : I → Bool → Sym2 V → V × C)
    {A : I → Finset (Sym2 V)} {f : I → Sym2 V → ℝ}

variable {l a} {z : Arc V I U → ℤ} {B : Node V J I C → ℤ}

variable {T E : I → Finset (Sym2 V)} {o : I → V → V → Bool}
    {M : Finset (Sym2 V)} {c : I → V → V → C}
    {k : ℕ} {D : Node V J I (Option C) → ℤ}

open Potential

noncomputable def subset (T : I → Finset (Sym2 V)) (M : Finset (Sym2 V))
    (z : Arc V I U → ℤ) (i : I × Bool) :=
  piece (T i.1 \ M) (pick z i.1) i.2

omit [Fintype C] [Fintype J] in
theorem Plan.fits (h : Plan l (bins E o c) (sets T M) f z D)
    (hs : ∀ i, E i ⊆ T i) (hq : Fits l T o (2*k))
    (hf : ∀ i, Flow (E i) M (o i) (1/2) (f i)) :
    Fits (l.branch (mark z)) (subset T M z) (o ∘ Prod.fst) k := by
  rintro ⟨i,d⟩ v b
  rw [branch_stripe]
  exact h.bound hs hq hf i v b d

omit [Fintype C] [Fintype J] in
theorem Plan.allocated (h : Plan l (bins E o c) (sets T M) f z D)
    (hs : ∀ i, E i ⊆ T i) (hq : Fits l T o (2*k))
    (hf : ∀ i, Flow (E i) M (o i) (1/2) (f i))
    (hm : ∀ i e, e ∈ T i → e ∈ M → e ∈ E i) (i : I) (d : Bool) :
    Allocated (T i) (E i) M (o i) (c i) (1/2) (subset T M z (i,d)) d k := by
  refine ⟨filter_subset _ _,⟨fun v b => (Nat.le_add_right _ _).trans
    (h.bound hs hq hf i v b d)⟩,?_,?_⟩
  · intro v b
    obtain ⟨t,ht,ht'⟩ := (hf i).totals v b
    simp only [subset,piece_main (hs i)]
    exact (h.main hs i v b).accuracy ht (Nat.cast_le.mpr (card_le_card sdiff_subset)) ht' d
  · intro v b p
    have hh := h.extra hm i v b p d
    have hc : ∀ e ∈ category (T i) (E i) (o i) (c i) v b p, f i e = 1/2 :=
      fun e he => (hf i).other e (mem_filter.mp he).2.1
    rw [target_const hc] at hh
    simp only [subset,piece_other (hm i)]
    exact hh

end LinearArboricity.Channel
