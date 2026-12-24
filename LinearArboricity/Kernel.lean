import LinearArboricity.BodyPrepared
import LinearArboricity.CycleSets

/-! The kernel and the forward edges in §9.2.1. Vertices of the kernel
may all have the same final rank. The removed vertices have distinct ranks. -/

open Finset SimpleGraph
open scoped Classical

namespace LinearArboricity.Potential

universe u

variable {V : Type u} [Fintype V] {G : SimpleGraph V} {U K : Finset V}
    {h : V → ℕ} {a : ℝ}

noncomputable def ahead (G : SimpleGraph V) (U : Finset V) (h : V → ℕ) (x : V) :=
  (G.neighborFinset x ∩ U).filter fun y => h x < h y

structure Kernel (G : SimpleGraph V) (U K : Finset V) (h : V → ℕ) (a : ℝ) : Prop where
  inside : K ⊆ U
  high : ∀ x ∈ K, a ≤ degIn G K x
  last : ∀ x ∈ U, ∀ y ∈ K, h x ≤ h y
  strict : ∀ x ∈ U, x ∉ K → ∀ y ∈ U, h x = h y → x = y
  forward : ∀ x ∈ U, x ∉ K → ((ahead G U h x).card : ℝ) < a

theorem peel (G : SimpleGraph V) (U : Finset V) (a : ℝ) :
    ∃ (K : Finset V) (h : V → ℕ), Kernel G U K h a := by
  induction U using Finset.strongInductionOn with
  | _ U ih =>
    by_cases hn : ∃ v ∈ U, (degIn G U v : ℝ) < a
    · obtain ⟨v,hv,hl⟩ := hn
      obtain ⟨K,h,p⟩ := ih (U.erase v) (erase_ssubset hv)
      let f x := if x = v then 0 else h x + 1
      refine ⟨K,f,p.inside.trans (erase_subset _ _),p.high,?_,?_,?_⟩
      · intro x hx y hy
        have hne := (mem_erase.mp (p.inside hy)).1
        by_cases he : x = v
        · simp [f,he]
        · simpa [f,he,hne] using p.last x (mem_erase.mpr ⟨he,hx⟩) y hy
      · intro x hx hn y hy he
        by_cases hxv : x = v
        · by_cases hyv : y = v
          · exact hxv.trans hyv.symm
          · simp [f,hxv,hyv] at he
        · by_cases hyv : y = v
          · simp [f,hxv,hyv] at he
          · exact p.strict x (mem_erase.mpr ⟨hxv,hx⟩) hn y (mem_erase.mpr ⟨hyv,hy⟩)
              (by simpa [f,hxv,hyv] using he)
      · intro x hx hn
        by_cases he : x = v
        · subst x
          exact lt_of_le_of_lt (Nat.cast_le.mpr (card_le_card (filter_subset _ _))) hl
        have hsub : ahead G U f x ⊆ ahead G (U.erase v) h x := by
          intro y hy
          obtain ⟨hh,hlt⟩ := mem_filter.mp hy
          obtain ⟨ha,hb⟩ := mem_inter.mp hh
          have hne : y ≠ v := by
            intro eq
            simp [eq,f] at hlt
          exact mem_filter.mpr ⟨mem_inter.mpr ⟨ha,mem_erase.mpr ⟨hne,hb⟩⟩,
            by simpa [f,he,hne] using hlt⟩
        exact lt_of_le_of_lt (Nat.cast_le.mpr (card_le_card hsub))
          (p.forward x (mem_erase.mpr ⟨he,hx⟩) hn)
    · push Not at hn
      exact ⟨U,fun _ => 0,Subset.refl _,hn,by simp,fun _ hx h => (h hx).elim,
        fun _ hx h => (h hx).elim⟩

end LinearArboricity.Potential
