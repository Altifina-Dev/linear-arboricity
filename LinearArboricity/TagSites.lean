import LinearArboricity.TagCount

/-! Each input belongs to only a bounded number of expanders. This
bound is independent of the order of the graph. -/

open Finset
open scoped Classical

namespace LinearArboricity.Fragments
open TagTest

universe u v w z a

variable {E : Type u} {V : Type v} {J : Type w} {I : Type z} {W : Type a}
    [Fintype V] [Fintype I] [Fintype J] [Fintype W]
    {T : J → I → V → Finset E} {name : E → W} {bit : E → Bool}
    {k K b N : ℝ} {cap : J → ℝ}

noncomputable def sites (T : J → I → V → Finset E) (name : E → W) (w : W) :=
  univ.filter fun j => ∃ i v, 0 < uses T name j i v w

omit [Fintype W] in
theorem Law.site_count (h : Law T name k K cap N) (w : W) :
    ((sites T name w).card : ℝ) ≤ N := by
  let f (j : J) := ∑ i, ∑ v, (uses T name j i v w : ℝ)
  have he (j) (hj : j ∈ sites T name w) : 1 ≤ f j := by
    obtain ⟨i,v,hv⟩ := (mem_filter.mp hj).2
    exact (show (1 : ℝ) ≤ uses T name j i v w by exact_mod_cast hv).trans
      ((single_le_sum (f := fun u => (uses T name j i u w : ℝ)) (fun _ _ => by positivity)
        (mem_univ v)).trans (single_le_sum (f := fun i =>
          ∑ u, (uses T name j i u w : ℝ)) (fun _ _ => by positivity) (mem_univ i)))
  have hh := sum_le_sum he
  rw [sum_const,nsmul_eq_mul,mul_one] at hh
  exact hh.trans ((sum_le_sum_of_subset_of_nonneg (subset_univ _)
    (fun _ _ _ => by unfold f; positivity)).trans (h.total w))

variable {L : Type a} [Fintype L] {A D H : ℝ} {test : L → Test W}

theorem Law.column (h : Law T name k K cap N) (w : W) {n : ℝ}
    (hn : 0 ≤ n) (S : J → Finset L)
    (hs : ∀ j, ((S j).card : ℝ) ≤ n)
    (ha : ∀ i, w ∈ (test i).read → ∃ j ∈ sites T name w, i ∈ S j) :
    ((univ.filter fun i => w ∈ (test i).read).card : ℝ) ≤ N*n := by
  let R := sites T name w
  have hh : (univ.filter fun i => w ∈ (test i).read) ⊆ R.biUnion S := fun i hi =>
    mem_biUnion.mpr (ha i (mem_filter.mp hi).2)
  calc
    _ ≤ ((∑ j ∈ R, (S j).card : ℕ) : ℝ) :=
      Nat.cast_le.mpr ((card_le_card hh).trans card_biUnion_le)
    _ ≤ ∑ _j ∈ R, n := by
      rw [Nat.cast_sum]
      exact sum_le_sum (fun j _ => hs j)
    _ ≤ N*n := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (h.site_count w) hn

open Real

theorem Law.schedule (h : Law T name k K cap N) {n : ℝ} (hn : 0 ≤ n)
    (S : J → Finset L) (hs : ∀ j, ((S j).card : ℝ) ≤ n)
    (ha : ∀ w i, w ∈ (test i).read → ∃ j ∈ sites T name w, i ∈ S j)
    (hr : ∀ i, H ≤ (test i).rate)
    (hd : ∀ i, 4*(1 + 2*(test i).read.card*D) ≤ (test i).rate)
    (hh : N*n * exp (-H/4) ≤ A) : Scheduled test A D :=
  scheduled_of_count hr hd (fun w => h.column w hn S hs (ha w)) hh

theorem read_pair {j : J} {x y : V} {w : W}
    (h : w ∈ pair_inputs (uses T name j) x y) : j ∈ sites T name w := by
  obtain ⟨i,hi⟩ := (mem_filter.mp h).2
  exact mem_filter.mpr ⟨mem_univ _,i,hi.elim (fun h => ⟨x,h⟩) (fun h => ⟨y,h⟩)⟩

theorem read_linear {j : J} {i : I} {Y : Finset V} {w : W}
    (h : w ∈ inputs (uses T name j i) Y) : j ∈ sites T name w := by
  obtain ⟨v,_,hv⟩ := mem_biUnion.mp h
  exact mem_filter.mpr ⟨mem_univ _,i,v,(mem_filter.mp hv).2⟩

theorem read_family {P : Finset J} {i : I} {w : W}
    (h : w ∈ inputs (fun v z => ∑ j ∈ P, uses T name j i v z) univ) :
    ∃ j ∈ sites T name w, j ∈ P := by
  obtain ⟨v,_,hv⟩ := mem_biUnion.mp h
  have hh : 0 < ∑ j ∈ P, uses T name j i v w := (mem_filter.mp hv).2
  by_contra! hn
  have he : ∑ j ∈ P, uses T name j i v w = 0 := by
    refine sum_eq_zero fun j hj => Nat.eq_zero_of_not_pos ?_
    intro hp
    exact hn j (mem_filter.mpr ⟨mem_univ _,i,v,hp⟩) hj
  omega

end LinearArboricity.Fragments
