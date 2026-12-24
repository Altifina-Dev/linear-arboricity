import LinearArboricity.ForwardChain

/-! Initial and inherited forward bounds. -/

open Finset SimpleGraph Real
open scoped Classical

namespace LinearArboricity.Payment.Coarse
open Splitting Potential Scale

universe u

variable {V : Type u} [Fintype V] {d k r l u : ℕ} {m α : ℝ} {M G H L W : SimpleGraph V}
    {X U Z : Finset V} {P : Finset (SimpleGraph V)} {o : V → V → Bool}
    {T E Y S : Finset (Sym2 V)} {rank : V → ℕ} {a : V → V → ℕ}
    {x y : V} {i j b : Bool} {e : Sym2 V}
    {A : Type*} [Fintype A] {μ : A → V → ℝ} {N : A → ℝ}
    {B : Finset ↥S} {F : Bool → Finset (Sym2 V)}
    {s : ℕ} {ks : List ℕ} {R : Finset (Sym2 V)} {J : Fin ks.length → Finset (Sym2 V)}
    {L' M' : SimpleGraph V} {X' : Finset V}

omit [Fintype A]

lemma Front.total (h : Front H U rank d k T E)
    (he : E ⊆ kernelSet H U) (x : V) (hx : x ∉ U) :
    ((ahead (portion H T) univ rank x).card:ℝ) ≤ 3/L2 d * k + 16 := by
  refine le_trans (Nat.cast_le.mpr (card_le_card ?_)) (h x hx)
  intro y hy
  obtain ⟨hy,hz⟩ := mem_filter.mp hy
  obtain ⟨ha,hu⟩ := mem_inter.mp hy
  have hh := (mem_neighborFinset _ _ _).mp ha
  have hn : s(x,y) ∉ E := fun h' => hx (mem_kernelSet.mp (he h')).2.1
  exact mem_filter.mpr ⟨mem_inter.mpr ⟨(mem_neighborFinset _ _ _).mpr
    ⟨hh.1,mem_sdiff.mpr ⟨hh.2,hn⟩⟩,hu⟩,hz⟩

variable {θ ρ : ℝ} {D : Finset (Finset V)} {q : ℕ}

theorem ready_front (h : ReadyGroups G L M H D P U X q d ks s a rank o L' M' X' R J)
    (hb : Body.Prepared G L M H P d ρ θ)
    (he : d = 2*q+1) (hq : 1 ≤ q)
    (ho : Kernel H univ U rank (d/L2 d)) :
    Front H U rank d s R (R ∩ kernelSet H U) ∧
      ∀ j, Front H U rank d (ks.get j) (J j) (J j ∩ kernelSet H U) := by
  refine fronts h.history hb.bundle (Subset.refl _) ?_ ?_
  · intro x hx
    refine le_trans (b := ((ahead H univ rank x).card:ℝ)) ?_
      ((ho.forward x (mem_univ _) hx).le.trans ?_)
    · apply Nat.cast_le.mpr
      refine card_le_card ?_
      intro y hy
      obtain ⟨hy,hz⟩ := mem_filter.mp hy
      obtain ⟨ha,hu⟩ := mem_inter.mp hy
      exact mem_filter.mpr ⟨mem_inter.mpr ⟨(mem_neighborFinset _ _ _).mpr
        ((mem_neighborFinset _ _ _).mp ha).1,hu⟩,hz⟩
    · have hp : (0:ℝ) < L2 d := exp_pos _
      have hh : (d:ℝ) ≤ 3*q := by exact_mod_cast (show d ≤ 3*q by omega)
      rw [div_mul_eq_mul_div]
      linarith only [div_le_div_of_nonneg_right hh hp.le]
  · symm
    refine inter_eq_right.mpr ?_
    have hh : H ≤ G \ (L ⊔ M) := by
      rw [hb.bundle.cover]
      exact le_sup_left
    intro e he
    exact mem_list.mpr (edgeSet_mono hh (mem_edgeFinset.mp (mem_filter.mp he).1))

end LinearArboricity.Payment.Coarse
