import LinearArboricity.Waiting

/-! The interval bound of §9.1.4. At a full block charge the excess to
the drop in the maximal allowed weight of the following block. -/

open Finset
open scoped Classical

namespace LinearArboricity.Protect

universe u

variable {V : Type u} {S T : Finset V} {n : ℕ} {μ : V → ℝ} {a L : ℝ}

lemma top (μ : V → ℝ) (h : n ≤ S.card) :
    ∃ B ⊆ S, B.card = n ∧ ∀ x ∈ B, ∀ y ∈ S \ B, μ y ≤ μ x := by
  induction n generalizing S with
  | zero => exact ⟨∅, empty_subset _, rfl, by simp⟩
  | succ n ih =>
    obtain ⟨x, hx, hm⟩ := exists_max_image S μ (card_pos.mp (by omega))
    obtain ⟨B, hb, hc, hp⟩ := ih (S := S.erase x) (by rw [card_erase_of_mem hx]; omega)
    have hn : x ∉ B := fun h => (mem_erase.mp (hb h)).1 rfl
    refine ⟨insert x B, insert_subset hx (hb.trans (erase_subset _ _)),
      by rw [card_insert_of_notMem hn, hc], ?_⟩
    intro u hu y hy
    obtain ⟨hy', hy''⟩ := mem_sdiff.mp hy
    rcases mem_insert.mp hu with rfl | hu
    · exact hm _ hy'
    · exact hp u hu y (mem_sdiff.mpr ⟨mem_erase.mpr
        ⟨fun e => hy'' (mem_insert.mpr (.inl e)), hy'⟩, fun h => hy'' (mem_insert_of_mem h)⟩)

structure Blocks (μ : V → ℝ) (n : ℕ) (S : Finset V) (P : Finset (Finset V)) : Prop where
  size : ∀ B ∈ P, B ⊆ S ∧ B.card = n
  apart : ∀ B ∈ P, ∀ C ∈ P, ∀ x ∈ B, x ∈ C → B = C
  bound : ∀ L : ℝ, 0 ≤ L → (∀ x ∈ S, μ x ≤ L) →
    ∀ a : ℝ, 0 ≤ a → a ≤ 1 → ∀ T : Finset V,
    (∀ B ∈ P, ((B ∩ T).card : ℝ) ≤ a * n) →
      ∑ x ∈ S ∩ T, μ x ≤ a * ∑ x ∈ S, μ x + n * L

lemma upper (h : ∀ x ∈ S, μ x ≤ L) (T : Finset V) :
    ∑ x ∈ S ∩ T, μ x ≤ ((S ∩ T).card : ℝ) * L := by
  simpa [nsmul_eq_mul] using sum_le_sum (s := S ∩ T) fun x hx => h x (mem_inter.mp hx).1

lemma blocks (hn : 0 < n) (h : ∀ x ∈ S, 0 ≤ μ x) : ∃ P, Blocks μ n S P := by
  suffices ∀ k : ℕ, ∀ S : Finset V, S.card < k → (∀ x ∈ S, 0 ≤ μ x) →
      ∃ P, Blocks μ n S P from this _ S (Nat.lt_succ_self _) h
  intro k
  induction k with
  | zero => intro S hs; omega
  | succ k ih =>
    intro S hs hm
    by_cases hc : S.card < n
    · refine ⟨∅, by simp, by simp, ?_⟩
      intro L hl hu a ha _ T _
      have hh : ((S ∩ T).card : ℝ) ≤ n := by
        exact_mod_cast (card_le_card inter_subset_left).trans hc.le
      exact (upper hu _).trans ((mul_le_mul_of_nonneg_right hh hl).trans
        (le_add_of_nonneg_left (mul_nonneg ha (sum_nonneg hm))))
    obtain ⟨B, hb, he, ht⟩ := top μ (le_of_not_gt hc)
    have hs' := card_sdiff_add_card_eq_card hb
    obtain ⟨P, p⟩ := ih (S \ B) (by omega) fun x hx => hm x (mem_sdiff.mp hx).1
    have hh (C) (hC : C ∈ P) (x) (hx : x ∈ C) := (mem_sdiff.mp ((p.size C hC).1 hx)).2
    refine ⟨insert B P, ?_, ?_, ?_⟩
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
