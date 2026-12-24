import LinearArboricity.CopyGraph

/-! Label clean traversals by their actual edges. The number of
occurrences of each label is inherited from the real incidence lists. -/

open Finset Real SimpleGraph
open scoped Classical

namespace LinearArboricity.Splitting
open Diffusion Potential

universe u

variable {V J I : Type u} [Fintype V] [Fintype J] [Fintype I] {F : SimpleGraph V}
    {h n : V → ℝ} {S : V → Finset J} {R : I → Finset J} {D K : ℕ} {a c x : ℝ}

variable {A : V → V → J} {U : Finset V} {T : V → Finset J} {z : J → Bool}

variable {W : Type u} {P : Finset (Sym2 W)}
    {A' : V → V → Sym2 W} {S' : V → Finset (Sym2 W)}

noncomputable def label (F : SimpleGraph V) (A : V → V → Sym2 W) (P : Finset (Sym2 W))
    (i j : V) : Option ↥P :=
  if F.Adj i j then (if he : A i j ∈ P then some ⟨A i j,he⟩ else none) else none

omit [Fintype V] in
theorem label_name {i j : V} {e : ↥P} (h : label F A' P i j = some e) :
    F.Adj i j ∧ A' i j = e.val := by
  unfold label at h
  split_ifs at h with h₁ h₂
  exact ⟨h₁,congrArg Subtype.val (Option.some.inj h)⟩

noncomputable local instance (priority := 2500) symDec : DecidableEq (Sym2 W) :=
  fun _ _ => Classical.propDecidable _

noncomputable local instance (priority := 2500) subDec (Q : Finset (Sym2 W)) :
    DecidableEq ↥Q := fun _ _ => Classical.propDecidable _

theorem Names.label_ends (a : Names F A' S') (c : Counts D S' 2) (e : ↥P) :
    (ends (label F A' P) e).card ≤ 2 := by
  apply le_trans _ (show (sites S' e.val).card ≤ 2 by exact_mod_cast c.overlap e.val)
  apply card_le_card
  intro i hi
  obtain ⟨_,j,hj⟩ := mem_filter.mp hi
  obtain ⟨he,hv⟩ := label_name hj
  exact mem_filter.mpr ⟨mem_univ _,hv ▸ a.edge i j he⟩

theorem Names.label_size (a : Names F A' S') (c : Counts D S' 2) (i : V) :
    (labels (label F A' P) i).card ≤ D := by
  apply le_trans _ (c.size i)
  apply card_le_card_of_injOn Subtype.val _ (fun _ _ _ _ he => Subtype.ext he)
  intro e he
  obtain ⟨_,j,hj⟩ := mem_filter.mp (mem_filter.mp he).2
  obtain ⟨he,hv⟩ := label_name hj
  exact hv ▸ a.edge i j he

end LinearArboricity.Splitting
