import LinearArboricity.FullLocalRound

/-! Half of the arrivals, up to bounded error, can be chosen by
one decision per block even if the two ends of a block must have
opposite decisions. The same estimate applies to later rounds. -/

open Finset
open scoped Classical

namespace LinearArboricity.Separation

universe u

variable {V : Type u} [Fintype V] {C S : V → Finset V} {k : ℕ}

private noncomputable def matrix (C S : V → Finset V) (b : V → Bool)
    (v : V) (B : Finset V) : ℝ :=
  ∑ u ∈ (S v).filter (fun u ↦ block C u = B), if b u then 1 else -1

private theorem matrix_sum (C S : V → Finset V) (b : V → Bool) (v : V)
    (x : Finset V → ℝ) :
    ∑ B, matrix C S b v B * x B =
      (∑ u ∈ S v, if b u then x (block C u) else 1 - x (block C u)) -
      ∑ u ∈ S v, if b u then 0 else 1 := by
  rw [← sum_sub_distrib,← sum_fiberwise (S v) (block C)]
  apply sum_congr rfl
  intro B _
  rw [matrix,sum_mul]
  apply sum_congr rfl
  intro u hu
  rw [(mem_filter.mp hu).2]
  split <;> ring

private theorem matrix_support (h : Conflicts C k) (hs : ∀ v, S v ⊆ arrivals C v)
    (b : V → Bool) (B : Finset V) :
    (univ.filter fun v ↦ matrix C S b v B ≠ 0).card ≤ 4 := by
  apply le_trans _ (h.column B)
  apply card_le_card
  intro v hv
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  by_contra hn
  apply (mem_filter.mp hv).2
  have he : (S v).filter (fun u ↦ block C u = B) = ∅ := by
    refine eq_empty_iff_forall_notMem.mpr fun u hu ↦ hn ?_
    obtain ⟨hu,he⟩ := mem_filter.mp hu
    exact mem_image.mpr ⟨u,hs v hu,he⟩
  simp [matrix,he]

private theorem matrix_entry (h : Conflicts C k) (hs : ∀ v, S v ⊆ arrivals C v)
    (b : V → Bool) (v : V) (B : Finset V) :
    |matrix C S b v B| ≤ 2 := by
  let T := (S v).filter (fun u ↦ block C u = B)
  have ht : T.card ≤ 2 := by
    rcases T.eq_empty_or_nonempty with ht|⟨u,hu⟩
    · simp [ht]
    obtain ⟨hu,he⟩ := mem_filter.mp hu
    have hh : B.card ≤ 2 := he ▸ h.block_size (arrival_live (hs v hu))
    apply le_trans _ hh
    apply card_le_card
    intro w hw
    rw [← (mem_filter.mp hw).2]
    exact mem_insert_self _ _
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have eq (u : V) : |if b u then (1:ℝ) else -1| = 1 := by split <;> norm_num
  change (∑ u ∈ T, |if b u then (1:ℝ) else -1|) ≤ 2
  simp_rw [eq]
  rw [sum_const,nsmul_eq_mul,mul_one]
  exact_mod_cast ht

theorem Conflicts.portion (h : Conflicts C k) (hs : ∀ v, S v ⊆ arrivals C v)
    (b : V → Bool) (p : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1) :
    ∃ choice : Finset V → Bool, ∀ v,
      |(((S v).filter (fun u ↦ choice (block C u) = b u)).card : ℝ) -
        ∑ u ∈ S v, if b u then p else 1-p| ≤ 8 := by
  obtain ⟨z,hz,_,he⟩ := round_sparse (matrix C S b) (matrix_support h hs b)
    (matrix_entry h hs b) (fun _ ↦ p) (fun _ ↦ ⟨hp,hp'⟩)
  let c := fun B ↦ decide (z B = 1)
  refine ⟨c,fun v ↦ ?_⟩
  have hh := he v
  rw [matrix_sum,matrix_sum,sub_sub_sub_cancel_right] at hh
  have ht : (((S v).filter (fun u ↦ c (block C u) = b u)).card : ℝ) =
      ∑ u ∈ S v, if b u then z (block C u) else 1-z (block C u) := by
    rw [← sum_boole]
    apply sum_congr rfl
    intro u _
    rcases hz (block C u) with ha|ha <;> cases hb : b u <;> simp [c,ha]
  rwa [ht]

end LinearArboricity.Separation
