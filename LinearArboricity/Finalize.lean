import LinearArboricity.Unblocked
import LinearArboricity.CycleIndex
import LinearArboricity.LoadTable

/-! Deduction of the host for §4 from the output of the stages and the four
rows of §12. In the unmarked case there are no new pendant edges. -/

open Finset SimpleGraph Real
open scoped Classical

namespace LinearArboricity.Cycles

universe u

variable {V : Type u} [Fintype V] {n d q : ℕ} {G B N : SimpleGraph V}
    {X Z : Finset V} {A : Finset (Finset V)} {θ τ Λ d' : ℝ}
    {F : Fin q → SimpleGraph V} {r : Fin q} {C L : Fin n → SimpleGraph V}
    {k : Fin n → Kind}

def clean (L : Fin n → SimpleGraph V) (Z : Finset V) (i : Fin n) :=
  keep (L i) (· ∉ Z)

omit [Fintype V] in
lemma clean_le (L : Fin n → SimpleGraph V) (Z : Finset V) (i : Fin n) :
    clean L Z i ≤ L i := keep_le _ _

theorem finalize (hθ : 0 < θ) (hθ' : θ < 1 / 10) (hd : (1 : ℝ) ≤ d)
    (ht : 40 * (log d)^8 ≤ (d : ℝ) ^ (0.04 : ℝ)) (ha : ExteriorFamily A d)
    (h : Cover.Initial G A d B N X) (p : Preserved B N (F r) X Z A)
    (color : Coloring G F r) (a : Index F r C) (sub : ∀ i, L i ≤ C i)
    (rows : Table (clean L Z) k d θ τ Λ d') :
    ∃ T : Fin n → SimpleGraph V, Host G A d θ (Function.Embedding.refl V) G F r
      (keep (F r) (· ∈ Z)) (freeEdges (F r) Z) T := by
  obtain ⟨T, trunc⟩ := truncate (clean L Z) d
  have hc (i) := (clean_le L Z i).trans (sub i)
  have he (i) := (trunc.subset i).trans (hc i)
  have b := rows.budget trunc hθ hθ'
    (fun i j hij => (a.separate color hij).mono (edgeSet_mono (hc i)) (edgeSet_mono (hc j)))
    (fun i x => (degree_le_of_le (hc i)).trans (a.two color i x))
  refine ⟨T, fun _ _ e => e, color.sub, color.unique, color.receiver, p.split h,
    free_separate _ _, p.matching h, fun _ hs => p.coverage h hd ha ht hs,
    color.degree, b, ?_, ?_, ?_⟩
  · intro j
    obtain ⟨i, _, hs⟩ := a.sub j
    exact (he j).trans (hs.trans (color.sub i))
  · intro j x y e
    have hh := trunc.subset j e
    refine ⟨(p.free h).mpr hh.2.1, (p.free h).mpr hh.2.2, fun hm => ?_⟩
    obtain ⟨i, hi, hs⟩ := a.sub j
    exact hi ((color.unique x y (color.sub r hm.1)).unique (hs (he j e)) hm.1)
  · intro i hi x w hw
    obtain ⟨j, hj⟩ := a.covers i hi x w hw
    refine ⟨j, fun _ e => ?_⟩
    have hh := edgeSet_mono (he j) e
    rw [hj] at hh
    exact hh

end LinearArboricity.Cycles
