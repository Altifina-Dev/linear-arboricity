import LinearArboricity.Kernel

/-! Separating forward pairs confines all remaining cycles to the kernel.
The same peeling proof orients any locally sparse vertex set. -/

open Finset SimpleGraph
open scoped Classical

namespace LinearArboricity.Potential

universe u

variable {V : Type u} [Fintype V] {G H : SimpleGraph V} {U K : Finset V}
    {h : V → ℕ} {a : ℝ}

theorem Kernel.cycles (hk : Kernel G univ K h a)
    (hs : ∀ x, x ∉ K → (ahead H univ h x).card ≤ 1) {v : V}
    {p : H.Walk v v} (hp : p.IsCycle) : ∀ x ∈ p.support, x ∈ K := by
  intro x hx
  by_contra hn
  have he : p.support.toFinset.Nonempty := ⟨x,List.mem_toFinset.mpr hx⟩
  obtain ⟨y,hy,hmin⟩ := exists_min_image p.support.toFinset h he
  have hxy := hmin x (List.mem_toFinset.mpr hx)
  have hyk : y ∉ K := by
    intro hh
    have eq := (hk.last x (mem_univ _) y hh).antisymm hxy
    exact hn ((hk.strict x (mem_univ _) hn y (mem_univ _) eq).symm ▸ hh)
  let c := p.rotate (List.mem_toFinset.mp hy)
  have hc : c.IsCycle := hp.rotate _
  have sub (z : V) (hz : s(y,z) ∈ c.edges) : z ∈ ahead H univ h y := by
    have hz' := (p.rotate_edges (List.mem_toFinset.mp hy)).mem_iff.mp hz
    have adj : H.Adj y z := p.edges_subset_edgeSet hz'
    have hle := hmin z (List.mem_toFinset.mpr (p.snd_mem_support_of_mem_edges hz'))
    exact mem_filter.mpr ⟨mem_inter.mpr ⟨(H.mem_neighborFinset y z).mpr adj,mem_univ _⟩,
      lt_of_le_of_ne hle fun eq => adj.ne (hk.strict y (mem_univ _) hyk z (mem_univ _) eq)⟩
  have hf := sub c.snd (Cycles.first_edge hc.not_nil)
  have hl := sub c.penultimate (by
    simpa only [Walk.snd_reverse, Walk.edges_reverse, List.mem_reverse] using
      Cycles.first_edge hc.reverse.not_nil)
  exact hc.snd_ne_penultimate (card_le_one.mp (hs y hyk) _ hf _ hl)

theorem sparse_orientation (G : SimpleGraph V) (U : Finset V) (a : ℝ)
    (hs : ∀ X ⊆ U, X.Nonempty → ∃ x ∈ X, (degIn G X x : ℝ) < a) :
    ∃ h : V → ℕ, (∀ x ∈ U, ∀ y ∈ U, h x = h y → x = y) ∧
      ∀ x ∈ U, ((ahead G U h x).card : ℝ) < a := by
  obtain ⟨K,h,p⟩ := peel G U a
  have he (x : V) : x ∉ K := by
    intro hx
    obtain ⟨y,hy,hl⟩ := hs K p.inside ⟨x,hx⟩
    exact hl.not_ge (p.high y hy)
  exact ⟨h,fun x hx => p.strict x hx (he x),fun x hx => p.forward x hx (he x)⟩

end LinearArboricity.Potential
