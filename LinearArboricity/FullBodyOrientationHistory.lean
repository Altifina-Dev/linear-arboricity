import LinearArboricity.FullBodyOrientation

/-! The orientation theorem for an arbitrary history. The ambient
graph for balls can contain deleted edges, whereas the source of
all occupied positions is precisely the graph W. -/

open Finset SimpleGraph Real
open scoped Classical

namespace LinearArboricity.Splitting
open Scale Payment Payment.Coarse Body Potential

universe u

variable {V : Type u} [Fintype V] {G H L N W : SimpleGraph V}
    {U X : Finset V} {q d s K : ℕ} {a : V → V → ℕ} {r : V → ℕ}
    {P : Finset (SimpleGraph V)} {ks : List ℕ}
    {m : ℝ} {o : V → V → Bool}
    {J : Type*} {μ : J → V → ℝ} {w : J → ℝ}
    {L' N' : SimpleGraph V} {X' : Finset V}
    {R : Finset (Sym2 V)} {F : Fin ks.length → Finset (Sym2 V)}

theorem History.orientations (h : Splitting.History G H U d m a o (tagCat P (flags r)) μ w
    L N X 0 q ks s (edgeList W) (kernelSet H U) L' N' X' R F)
    (hb : Body.Bundle W d P H) (ho : Kernel H univ U r (d/L2 d))
    (hr : Ranks G H d a) (hs : Stage.Schedule (Stage.minimum d) q ks s)
    (hd : Transfer.Large K d) (hp : Pool.Large d) (he : d = 2*q+1) :
    OrientedGroups G H d s ks R F := by
  have hq : 1 ≤ q := by have := hd.cover.degree; omega
  have hh : H ≤ W := by rw [hb.cover]; exact le_sup_left
  have hu : kernelSet H U = edgeList W ∩ kernelSet H U := by
    symm
    refine inter_eq_right.mpr ?_
    intro e ht
    exact mem_list.mpr (edgeSet_mono hh (mem_edgeFinset.mp (mem_filter.mp ht).1))
  have hs₀ : Front H U r d q (edgeList W) (kernelSet H U) := by
    intro x hx
    refine le_trans (b := ((ahead H univ r x).card:ℝ)) ?_
      ((ho.forward x (mem_univ _) hx).le.trans ?_)
    · apply Nat.cast_le.mpr
      refine card_le_card ?_
      intro y hy
      obtain ⟨hy,hz⟩ := mem_filter.mp hy
      obtain ⟨ha,hv⟩ := mem_inter.mp hy
      exact mem_filter.mpr ⟨mem_inter.mpr ⟨(mem_neighborFinset _ _ _).mpr
        ((mem_neighborFinset _ _ _).mp ha).1,hv⟩,hz⟩
    · have hq' : (d:ℝ) ≤ 3*q := by exact_mod_cast (show d ≤ 3*q by omega)
      rw [div_mul_eq_mul_div]
      linarith only [div_le_div_of_nonneg_right hq' hp.regular.pos.le]
  obtain ⟨hf,hf'⟩ := fronts h hb (Subset.refl _) hs₀ hu
  have hl : (ks.length:ℝ) ≤ 10*log d := by
    have hi := Real.log_le_log (by exact_mod_cast (show 0 < q by omega) : (0:ℝ) < q)
      (Nat.cast_le.mpr (show q ≤ d by omega))
    linarith only [hs.length,hi,hd.pos]
  have hx := Prime.last_branch h hu
  rw [zero_add] at hx
  intro x
  refine ⟨precedes r (a x),?_,hx.oriented hf ho hd hp
    (by have := hs.remainder.1; omega) hl x,?_⟩
  · intro u hm v hn had
    have ht : a x u ≠ a x v := fun hh => had.ne (hr.distinct x u hm v hn hh)
    unfold precedes
    omega
  · intro i
    obtain ⟨_,N₁,W₁,hi⟩ := Channel.history_at h hu i
    rw [zero_add] at hi
    exact hi.oriented (hf' i) ho hd hp (Waiting.cost_lower hs i)
      ((Nat.cast_le.mpr i.isLt).trans hl) x

theorem setup_orientations (b : Setup V) :
    OrientedGroups b.G b.H b.d b.n b.ks b.R b.E :=
  b.ready.history.orientations b.prepared.bundle b.opening.order b.opening.ranks b.schedule
    b.transfer b.large b.identity

end LinearArboricity.Splitting
