import LinearArboricity.InitialPotential

/-! A witness has at most sg + 1 possible roots. The charge seen by an
edge is controlled by one endpoint, even for an unbounded vertex set. -/

open Finset SimpleGraph
open scoped Classical

namespace LinearArboricity.Potential

universe u

variable {V : Type u} [Fintype V] {G : SimpleGraph V} {U : Finset V}
    {x : V} {D : ℝ} {w : V → V → ℝ} {m s k g : ℕ}

variable {E : Finset (Sym2 V)} {a : ℝ}

theorem reroot {r : Record V} {e : Sym2 V}
    (h : r ∈ family G x s g E) (he : e ∈ r.2) {y : V} (hy : y ∈ e) :
    r ∈ family G y s g E := by
  obtain ⟨h,hs⟩ := mem_filter.mp h
  obtain ⟨_,v,hw⟩ := mem_through.mp h
  refine mem_filter.mpr ⟨mem_through.mpr ⟨?_,v,hw⟩,hs⟩
  obtain ⟨b,rfl⟩ := Sym2.mem_iff_exists.mp hy
  exact (hw.contained _ _ he).1

theorem roots_le {r : Record V} (h : r ∈ family G x s g E) :
    ((univ.filter fun y => r ∈ family G y s g E).card : ℝ) ≤ (s*g+1 : ℕ) := by
  have hh : (univ.filter fun y => r ∈ family G y s g E) ⊆ r.1 :=
    fun _ hy => (mem_through.mp (mem_filter.mp (mem_filter.mp hy).2).1).1
  obtain ⟨_,v,hw⟩ := mem_through.mp (mem_filter.mp h).1
  have := hw.excess
  have := hw.small
  exact Nat.cast_le.mpr ((card_le_card hh).trans (by omega))

theorem per_edge (C : Record V → ℝ) (hc : ∀ r, 0 ≤ C r)
    (h : ∀ y, ∑ r ∈ family G y s g E, C r ≤ a) (e : Sym2 V) :
    (∑ y, ∑ r ∈ family G y s g E, if e ∈ r.2 then C r else 0) ≤
      ((s*g+1 : ℕ) : ℝ) * a := by
  induction e using Sym2.ind with
  | _ x z =>
    apply le_trans _ (mul_le_mul_of_nonneg_left (h x) (Nat.cast_nonneg _))
    let P (r : Record V) := s(x,z) ∈ r.2
    have hu (y : V) :
        (∑ r ∈ family G y s g E, if P r then C r else 0) =
        ∑ r, if r ∈ family G y s g E then (if P r then C r else 0) else 0 := by
      conv_rhs => rw [← sum_filter,show univ.filter (· ∈ family G y s g E) =
        family G y s g E by ext; simp]
    change (∑ y, ∑ r ∈ family G y s g E, if P r then C r else 0) ≤ _
    simp_rw [hu]
    rw [sum_comm,mul_sum]
    conv_rhs => rw [← show univ.filter (· ∈ family G x s g E) = family G x s g E by ext; simp,
      sum_filter]
    refine sum_le_sum fun r _ => ?_
    by_cases hmem : r ∈ family G x s g E
    · rw [if_pos hmem,← sum_filter,sum_const,nsmul_eq_mul]
      exact mul_le_mul (roots_le hmem) (by split <;> simp [hc])
        (by split <;> simp [hc]) (by positivity)
    · rw [if_neg hmem]
      apply sum_nonpos
      intro y _
      by_cases hyr : r ∈ family G y s g E
      · have hn : ¬ P r := fun he => hmem (reroot hyr he (Sym2.mem_mk_left _ _))
        simp [hyr,hn]
      · simp [hyr]

end LinearArboricity.Potential
