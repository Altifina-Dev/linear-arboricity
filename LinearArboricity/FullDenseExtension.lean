import LinearArboricity.DenseFourFinish

/-! Extension to one cluster, with no restriction on the ambient graph
apart from finiteness. Color is preserved on every previously colored edge. -/

open Finset SimpleGraph
open scoped Classical

namespace LinearArboricity.FullDense

universe u

open Dense

/-- Theorem 2.2. The condition d + 1 = 2q records oddness. -/
theorem extension :
    ∃ η : ℝ, 0 < η ∧ η < 1 / 10 ∧ ∃ D : ℕ, ∀ d q : ℕ, D ≤ d → d + 1 = 2*q →
      ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) (U : Finset V)
        (F : Fin q → SimpleGraph V),
      (∀ x ∈ U, G.degree x = d) → (U.card : ℝ) ≤ (1+η)*d →
      (∀ x ∈ U, (1-η)*d ≤ (degIn G U x : ℝ)) →
      Partitions (outsideClusters G {U}) F →
      (∀ i, (cutSize (F i) U : ℝ) ≤ η*d) →
      d + 1 ≤ U.card + (univ.filter fun i => Odd (cutSize (F i) U)).card →
      ∃ F', Partitions G F' ∧ (∀ i, F i ≤ F' i) ∧
        ∀ x y, (outsideClusters G {U}).Adj x y → ∀ i, (F' i).Adj x y ↔ (F i).Adj x y := by
  obtain ⟨η,hη,hs,D,h⟩ := Dense.extension.{u}
  refine ⟨η,hη,hs,D,?_⟩
  intro d q hd hq V _ G U F hg hu hmin hf hc ho
  have hh : CutRequirements F U d η := ⟨hc,by unfold oddCount; omega⟩
  have hm := size_ge hh hq.symm
  obtain ⟨v,_⟩ := card_pos.mp (show 0 < U.card by omega)
  letI : Nonempty V := ⟨v⟩
  obtain _|k := q
  · omega
  have he : d = 2*k+1 := by omega
  subst d
  obtain ⟨F',hf',hle⟩ := h k hd V G U F ⟨hu,fun x hx => ⟨hg x hx,hmin x hx⟩⟩ hf hh
  exact ⟨F',hf',hle,fun _ _ hxy => hf.adj_iff_of_extension hf' hle hxy⟩

end LinearArboricity.FullDense
