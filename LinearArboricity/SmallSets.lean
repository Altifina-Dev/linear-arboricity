import LinearArboricity.Basic

/-! Counting connected families of bounded size. Each such family
containing a fixed member lies in a bounded ball. It suffices to
count all small subsets of this ball. -/

open Finset
open scoped Classical

namespace LinearArboricity.Fragments

variable {J : Type*} {P Q B : Finset J} {x : J} {m n : ℕ}

noncomputable def smallSets (B : Finset J) (n : ℕ) :=
  B.powerset.filter fun T => T.card ≤ n

theorem mem_smallSets : P ∈ smallSets B n ↔ P ⊆ B ∧ P.card ≤ n := by simp [smallSets]

theorem smallSets_card (B : Finset J) (n : ℕ) :
    (smallSets B n).card ≤ (B.card+1)^n := by
  induction n with
  | zero =>
    rw [pow_zero]
    apply card_le_one.mpr
    intro P hP Q hQ
    have := (mem_smallSets.mp hP).2
    have := (mem_smallSets.mp hQ).2
    simp_all
  | succ n ih =>
    let A (x : J) := (smallSets B n).image (insert x)
    have hs : smallSets B (n+1) ⊆ B.biUnion A ∪ smallSets B n := by
      intro P hp
      obtain ⟨hb,hn⟩ := mem_smallSets.mp hp
      rcases P.eq_empty_or_nonempty with rfl|⟨x,hx⟩
      · exact mem_union_right _ (mem_smallSets.mpr ⟨hb,by simp⟩)
      apply mem_union_left
      refine mem_biUnion.mpr ⟨x,hb hx,mem_image.mpr
        ⟨P.erase x,mem_smallSets.mpr ⟨(erase_subset _ _).trans hb,?_⟩,insert_erase hx⟩⟩
      rw [card_erase_of_mem hx]
      omega
    apply (card_le_card hs).trans
    apply (card_union_le _ _).trans
    have hh : (B.biUnion A).card ≤ B.card * (B.card+1)^n := by
      apply card_biUnion_le.trans
      exact (sum_le_sum (s := B) (fun x _ => (show (A x).card ≤ _
        from card_image_le.trans ih))).trans_eq (by rw [sum_const,smul_eq_mul])
    rw [pow_succ',add_mul,one_mul]
    exact Nat.add_le_add hh ih

noncomputable def cloud (R : J → Finset J) (x : J) : ℕ → Finset J
  | 0 => {x}
  | n+1 => (cloud R x n).biUnion R ∪ cloud R x n

variable {R : J → Finset J}

theorem cloud_sub (R : J → Finset J) (x : J) (n : ℕ) :
    cloud R x n ⊆ cloud R x (n+1) := by
  rw [cloud]
  exact subset_union_right

theorem mem_cloud (R : J → Finset J) (x : J) (n : ℕ) : x ∈ cloud R x n := by
  induction n with
  | zero => simp [cloud]
  | succ n ih => exact cloud_sub R x n ih

theorem cloud_size (h : ∀ x, (R x).card ≤ m) (x : J) (n : ℕ) :
    (cloud R x n).card ≤ (m+1)^n := by
  induction n with
  | zero => simp [cloud]
  | succ n ih =>
    rw [cloud,pow_succ',add_mul,one_mul]
    apply (card_union_le _ _).trans
    refine Nat.add_le_add (card_biUnion_le.trans ?_) ih
    apply (sum_le_sum (s := cloud R x n) (fun y _ => h y)).trans
    rw [sum_const,smul_eq_mul,mul_comm]
    exact Nat.mul_le_mul_left m ih

def Linked (R : J → Finset J) (P : Finset J) :=
  ∀ Q ⊆ P, Q.Nonempty → Q ≠ P → ∃ x ∈ Q, ∃ y ∈ P \ Q, y ∈ R x

theorem Linked.cover (h : Linked R P) (hx : x ∈ P) (hp : P.card ≤ n) :
    P ⊆ cloud R x n := by
  have he (m : ℕ) : P ⊆ cloud R x m ∨ m < (P ∩ cloud R x m).card := by
    induction m with
    | zero => exact Or.inr (card_pos.mpr ⟨x,mem_inter.mpr ⟨hx,mem_cloud _ _ _⟩⟩)
    | succ m ih =>
      by_cases hg : P ⊆ cloud R x m
      · exact Or.inl (hg.trans (cloud_sub _ _ _))
      have hh : P ∩ cloud R x m ≠ P := by
        intro hh
        exact hg (fun i hi => (mem_inter.mp (show i ∈ P ∩ cloud R x m by rwa [hh])).2)
      obtain ⟨a,ha,b,hb,hr⟩ := h _ inter_subset_left
        ⟨x,mem_inter.mpr ⟨hx,mem_cloud _ _ _⟩⟩ hh
      obtain ⟨hb,hb'⟩ := mem_sdiff.mp hb
      have hb'' : b ∈ cloud R x (m+1) := by
        rw [cloud]
        exact mem_union_left _ (mem_biUnion.mpr ⟨a,(mem_inter.mp ha).2,hr⟩)
      have hd : P ∩ cloud R x m ⊂ P ∩ cloud R x (m+1) :=
        ⟨inter_subset_inter (Subset.refl _) (cloud_sub _ _ _),
          fun hh => hb' (hh (mem_inter.mpr ⟨hb,hb''⟩))⟩
      exact Or.inr (Nat.lt_of_le_of_lt (ih.resolve_left hg) (card_lt_card hd))
  exact (he n).resolve_right (not_lt.mpr ((card_le_card inter_subset_left).trans hp))

theorem linked_count (h : ∀ x, (R x).card ≤ m) (x : J)
    (F : Finset (Finset J)) (hf : ∀ P ∈ F, Linked R P ∧ x ∈ P ∧ P.card ≤ n) :
    F.card ≤ ((m+1)^n+1)^n := by
  have hh : F ⊆ smallSets (cloud R x n) n := by
    intro P hp
    obtain ⟨hl,hx,hn⟩ := hf P hp
    exact mem_smallSets.mpr ⟨hl.cover hx hn,hn⟩
  apply ((card_le_card hh).trans (smallSets_card _ _)).trans
  exact Nat.pow_le_pow_left (Nat.add_le_add_right (cloud_size h x n) 1) _

theorem all_linked (Q : Finset J → Prop) (h0 : Q ∅)
    (hu : ∀ A B, Disjoint A B → (∀ x ∈ A, ∀ y ∈ B, y ∉ R x) →
      Q A → Q B → Q (A ∪ B))
    (h : ∀ A ⊆ P, A.Nonempty → Linked R A → Q A) : Q P := by
  induction P using Finset.strongInductionOn with
  | _ P ih =>
    rcases P.eq_empty_or_nonempty with rfl | hp
    · exact h0
    by_cases hl : Linked R P
    · exact h _ (Subset.refl _) hp hl
    unfold Linked at hl
    push Not at hl
    obtain ⟨A,ha,hne,hne',hr⟩ := hl
    have hh : A ⊂ P := Finset.ssubset_iff_subset_ne.mpr ⟨ha,hne'⟩
    have ht : P \ A ⊂ P := by
      obtain ⟨x,hx⟩ := hne
      exact ⟨sdiff_subset,fun hv => (mem_sdiff.mp (hv (ha hx))).2 hx⟩
    exact (union_sdiff_of_subset ha) ▸ hu A (P \ A) disjoint_sdiff_self_right hr
      (ih A hh (fun B hb => h B (hb.trans ha)))
      (ih _ ht (fun B hb => h B (hb.trans sdiff_subset)))

end LinearArboricity.Fragments
