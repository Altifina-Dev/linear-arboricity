import LinearArboricity.WaitingCollection

/-! The return lemma for simple graphs. A cycle is encoded by a
sequence that ends at its base. -/

open Finset SimpleGraph
open scoped Classical

namespace LinearArboricity.Terminal.Collection
open LocalLemma Sampling Sequence

variable {V A I : Type*} [Fintype V] [Fintype A] [Fintype I] {G : SimpleGraph V}
    {s m D n t : ℕ} {P : I → Sequence G} {π : Continuation V A}
    {p : V → A → ℝ} {δ : ℝ}

theorem returns (h : Collection P s m n) (hd : ∀ u, G.degree u ≤ D)
    (hp : ∀ v a, 0 ≤ p v a)
    (hr : ∀ i b, t ≤ (((P i).tailPath b s).filter (rare π p δ)).card) :
    Returns p (fun i => (P i).passage π) (fun i => (P i).inside) t δ
      (2*(m*((m+1)*(D : ℝ)))*n) m := by
  refine ⟨fun _ _ _ h' => depends h', fun i => one ?_,
    fun i => Nat.cast_le.mpr (size.trans (h.upper i)),?_⟩
  · have := h.positive
    have := h.lower i
    omega
  intro u
  have ho (i) : ∃ b k, u ∈ (P i).inside →
      0 < k ∧ k < (P i).len ∧ k+s ≤ (P i).len ∧ (P i).turn b k = u := by
    by_cases hi : u ∈ (P i).inside
    · obtain ⟨b,k,hk⟩ := (P i).choose_side hi (h.lower i)
      exact ⟨b,k,fun _ => hk⟩
    · exact ⟨false,0,fun h => False.elim (hi h)⟩
  choose b k hk using ho
  let H := fun i => ((P i).tailPath (b i) s).filter (rare π p δ)
  refine ⟨H,fun i => (P i).specified π (b i), fun i x => (P i).visible π (b i) x s,
    fun i _ => hr i _,?_,?_,?_⟩
  · intro i _ v hv
    exact test hp (mem_filter.mp hv).1 (mem_filter.mp hv).2
  · intro i _ x y h'
    exact revealed h.positive (filter_subset _ _) h'
  · intro x
    have h' := h.count (π := π) (x := x)
      (univ.filter fun i => u ∈ (P i).inside ∧ (P i).visible π (b i) x s) u (hd u)
      (fun i hi => by
        obtain ⟨hu,hv⟩ := (mem_filter.mp hi).2
        obtain ⟨_,hk',hs,he⟩ := hk i hu
        exact ⟨b i,k i,hk',hs,he,hv⟩)
    exact_mod_cast h'

theorem avoid (h : Collection P s m n) (hd : ∀ u, G.degree u ≤ D)
    (hp : ∀ v a, 0 ≤ p v a) (ht : ∀ v, ∑ a, p v a = 1)
    (hδ : 0 ≤ δ) (hδ' : δ ≤ 1)
    (hr : ∀ i b, t ≤ (((P i).tailPath b s).filter (rare π p δ)).card)
    (hu : δ^t + m*((2*(m*((m+1)*(D : ℝ)))*n)*δ^t) ≤ 1/4) :
    ∃ x, 0 < weight p x ∧ ∀ i, ¬ (P i).passage π x :=
  (h.returns hd hp hr).avoid hp ht hδ hδ' (by positivity) hu

end LinearArboricity.Terminal.Collection
