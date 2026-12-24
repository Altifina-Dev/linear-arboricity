import LinearArboricity.WaitingProtect

/-! A certificate of the ordered blocks from §9.1.4. Every step
removes exactly the prescribed number of largest remaining entries.
The final remainder consists of all the points still unassigned. -/

open Finset
open scoped Classical

namespace LinearArboricity.Protect

universe u

variable {V : Type u} {S T : Finset V} {n : ℕ} {μ : V → ℝ} {a L : ℝ}

/-- The state consists of the remaining support, the sequence of
full blocks, and the final short suffix. Equal values may be ordered
arbitrarily. -/
inductive Descending (μ : V → ℝ) (n : ℕ) :
    Finset V → List (Finset V) → Finset V → Prop where
  | short {S : Finset V} (small : S.card < n) : Descending μ n S [] S
  | take {S B R : Finset V} {bs : List (Finset V)}
      (sub : B ⊆ S) (size : B.card = n)
      (highest : ∀ x ∈ B, ∀ y ∈ S \ B, μ y ≤ μ x)
      (rest : Descending μ n (S \ B) bs R) : Descending μ n S (B :: bs) R

structure OrderedBlocks (μ : V → ℝ) (n : ℕ) (S : Finset V) (P : Finset (Finset V)) : Prop
    extends Blocks μ n S P where
  order : ∃ bs : List (Finset V), ∃ R : Finset V,
    bs.toFinset = P ∧ Descending μ n S bs R

lemma ordered_blocks (hn : 0 < n) (h : ∀ x ∈ S, 0 ≤ μ x) : ∃ P, OrderedBlocks μ n S P := by
  suffices ∀ k : ℕ, ∀ S : Finset V, S.card < k → (∀ x ∈ S, 0 ≤ μ x) →
      ∃ P, OrderedBlocks μ n S P from this _ S (Nat.lt_succ_self _) h
  intro k
  induction k with
  | zero => intro S hs; omega
  | succ k ih =>
    intro S hs hm
    by_cases hc : S.card < n
    · refine ⟨∅, ⟨by simp, by simp, ?_⟩, [], S, by simp, .short hc⟩
      intro L hl hu a ha _ T _
      have hh : ((S ∩ T).card : ℝ) ≤ n := by
        exact_mod_cast (card_le_card inter_subset_left).trans hc.le
      exact (upper hu _).trans ((mul_le_mul_of_nonneg_right hh hl).trans
        (le_add_of_nonneg_left (mul_nonneg ha (sum_nonneg hm))))
    obtain ⟨B, hb, he, ht⟩ := top μ (le_of_not_gt hc)
    have hs' := card_sdiff_add_card_eq_card hb
    obtain ⟨P, p⟩ := ih (S \ B) (by omega) fun x hx => hm x (mem_sdiff.mp hx).1
    have hh (C) (hC : C ∈ P) (x) (hx : x ∈ C) := (mem_sdiff.mp ((p.size C hC).1 hx)).2
    obtain ⟨bs,R,hp,ho⟩ := p.order
    refine ⟨insert B P, ⟨?_, ?_, ?_⟩, B :: bs,R,by simp [hp],.take hb he ht ho⟩
    · intro C hC
      rcases mem_insert.mp hC with rfl | hC
      · exact ⟨hb, he⟩
      · exact ⟨(p.size C hC).1.trans sdiff_subset, (p.size C hC).2⟩
    · intro C hC D hD x hx hy
      rcases mem_insert.mp hC with rfl | hc' <;> rcases mem_insert.mp hD with rfl | hd'
      · rfl
      · exact (hh D hd' x hy hx).elim
      · exact (hh C hc' x hx hy).elim
      · exact p.apart _ hc' _ hd' _ hx hy
    · intro L hl hu a ha ha' T hsT
      obtain ⟨z, hz, hz'⟩ := exists_min_image B μ (card_pos.mp (by omega))
      have ht' := p.bound (μ z) (hm z (hb hz)) (ht z hz) a ha ha' T
        (fun C hC => hsT C (mem_insert_of_mem hC))
      have hu' := (upper (fun x hx => hu x (hb hx)) T).trans
        (mul_le_mul_of_nonneg_right (hsT B (mem_insert_self _ _)) hl)
      have hm' : (n : ℝ) * μ z ≤ ∑ x ∈ B, μ x := by
        simpa [nsmul_eq_mul, he] using sum_le_sum (s := B) hz'
      have hsum : ∑ x ∈ S ∩ T, μ x = ∑ x ∈ B ∩ T, μ x + ∑ x ∈ (S \ B) ∩ T, μ x := by
        have h1 : S ∩ T ∩ B = B ∩ T := by ext x; simp only [mem_inter]; grind
        have h2 : (S ∩ T) \ B = (S \ B) ∩ T := by ext x; simp only [mem_sdiff, mem_inter]; tauto
        rw [← sum_inter_add_sum_diff (S ∩ T) B, h1, h2]
      rw [hsum]
      rw [← sum_sdiff (f := μ) hb]
      linarith only [ht', hu', mul_le_mul_of_nonneg_left hm' ha,
        mul_nonneg (mul_nonneg (Nat.cast_nonneg n) (sub_nonneg.mpr ha'))
          (sub_nonneg.mpr (hu z (hb hz)))]

end LinearArboricity.Protect
