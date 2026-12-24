import LinearArboricity.StartPotential

/-! A group at the last cost cannot contain a witness. This also applies
to any subgraph of the group. -/

open Finset SimpleGraph
open scoped Classical

namespace LinearArboricity.Potential

universe u

variable {V : Type u} [Fintype V] {G : SimpleGraph V} {U : Finset V}
    {x : V} {D : ℝ} {w : V → V → ℝ} {m s k g : ℕ}

variable {H : SimpleGraph V} {v : V} {F E : Finset (Sym2 V)} {σ : ℝ}

theorem Witness.mono (a : Witness H v s g U F) (hle : H ≤ G) :
    Witness G v s g U F := by
  refine ⟨a.center,a.contained,a.robust,?_,a.excess,a.small,?_⟩
  · intro e he
    exact edgeSet_mono hle (a.sub _ he)
  · intro y hy
    obtain ⟨_,p,hp⟩ := mem_filter.mp (a.radius hy)
    exact mem_filter.mpr ⟨mem_univ _,p.map (.ofLE hle),by rwa [Walk.length_map]⟩

theorem terminal (hle : H ≤ G) (hE : ∀ e ∈ H.edgeSet, e ∈ E)
    (hσ : 1 ≤ σ) (h : phi G x s g E σ < 1)
    (hr : Returns H x g U) : U.card < 2*s := by
  by_contra! hmany
  obtain ⟨A,B,a,_⟩ := extract hr hmany
  have hm : (A,B) ∈ family G x s g E := mem_filter.mpr
    ⟨mem_through.mpr ⟨a.center,x,a.mono hle⟩,fun e he => hE e (a.sub e he)⟩
  have hp := zero_le_one.trans hσ
  exact h.not_ge ((one_le_pow₀ hσ (n := B.card)).trans
    (single_le_sum (f := fun r : Record V => σ^r.2.card)
      (fun r _ => pow_nonneg hp _) hm))

end LinearArboricity.Potential
