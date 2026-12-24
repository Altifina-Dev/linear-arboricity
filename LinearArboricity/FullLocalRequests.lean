import LinearArboricity.FullLocalBalance

/-! Claim on the three requests in §9.2.4. The additive constant
is independent of the degree. Only targets of the conflicts of
other vertices are counted. -/

open Finset
open scoped Classical

namespace LinearArboricity.Separation

universe u

variable {V : Type u} [Fintype V] {C S : V → Finset V} {k : ℕ}

private def code (a b : Bool) : Fin 6 :=
  if a then if b then 0 else 1 else if b then 5 else 4

private theorem code_eq (a b t : Bool) : ticket t (code a b) =
    if a = t then 0 else if b then 2 else 1 := by
  revert a b t
  decide

noncomputable def incoming (C : V → Finset V) (f : V → Fin 3) (v : V) (i : Fin 3) :=
  univ.filter fun u ↦ v ∈ C u ∧ f u = i

private theorem Conflicts.incoming_bound (h : Conflicts C k) (v : V) (f : V → Fin 3)
    (i : Fin 3) :
    (incoming C f v i).card ≤ ((arrivals C v).filter fun u ↦ f u = i).card + 2 := by
  have hh : incoming C f v i ⊆ ((arrivals C v).filter fun u ↦ f u = i) ∪ C v := by
    intro u hu
    by_cases hn : u ∈ C v
    · exact mem_union_right _ hn
    obtain ⟨_,hv,hi⟩ := mem_filter.mp hu
    exact mem_union_left _ (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hv,hn⟩,hi⟩)
  exact ((card_le_card hh).trans (card_union_le _ _)).trans (Nat.add_le_add le_rfl (h.size v))

theorem Conflicts.requests (h : Conflicts C k) :
    ∃ f, ProperOn C univ f ∧ ∀ v,
      ((incoming C f v 0).card : ℝ) ≤ k + 16 ∧
      ((incoming C f v 1).card : ℝ) ≤ 3 * k / 4 + 16 ∧
      ((incoming C f v 2).card : ℝ) ≤ (k:ℝ) / 4 + 16 := by
  let b := fun u ↦ lead (block C u) u
  obtain ⟨a,ha⟩ := h.portion (S := arrivals C) (fun _ ↦ Subset.rfl) b
    (1/2) (by norm_num) (by norm_num)
  let early := fun u ↦ a (block C u) = b u
  let L := fun v ↦ (arrivals C v).filter fun u ↦ ¬early u
  obtain ⟨z,hz⟩ := h.portion (S := L) (fun _ ↦ filter_subset _ _) (fun _ ↦ true)
    (1/4) (by norm_num) (by norm_num)
  obtain ⟨f,hf,he⟩ := h.extend (fun B ↦ code (a B) (z B))
  refine ⟨f,hf,fun v ↦ ?_⟩
  let late := fun u ↦ z (block C u) = true
  have eval (u) (hu : u ∈ arrivals C v) :
      f u = if early u then 0 else if late u then 2 else 1 :=
    (he u (arrival_live hu)).trans (code_eq _ _ _)
  have he₀ : ((arrivals C v).filter fun u ↦ f u = 0) = (arrivals C v).filter early := by
    ext u
    simp only [mem_filter]
    refine and_congr_right fun hu ↦ ?_
    rw [eval u hu]
    by_cases ha : early u <;> by_cases hz : late u <;> simp [ha,hz]
  have he₁ : ((arrivals C v).filter fun u ↦ f u = 1) = (L v).filter fun u ↦ ¬late u := by
    ext u
    simp only [L,mem_filter,and_assoc]
    refine and_congr_right fun hu ↦ ?_
    rw [eval u hu]
    by_cases ha : early u <;> by_cases hz : late u <;> simp [ha,hz]
  have he₂ : ((arrivals C v).filter fun u ↦ f u = 2) = (L v).filter late := by
    ext u
    simp only [L,mem_filter,and_assoc]
    refine and_congr_right fun hu ↦ ?_
    rw [eval u hu]
    by_cases ha : early u <;> by_cases hz : late u <;> simp [ha,hz]
  have t₀ := h.incoming_bound v f 0
  have t₁ := h.incoming_bound v f 1
  have t₂ := h.incoming_bound v f 2
  rw [he₀] at t₀
  rw [he₁] at t₁
  rw [he₂] at t₂
  have s₀ : |(((arrivals C v).filter early).card : ℝ) - (arrivals C v).card * (1/2)| ≤ 8 := by
    have hh := ha v
    have eq (u : V) : (if b u then (1:ℝ)/2 else 1-1/2) = 1/2 := by split <;> norm_num
    simp_rw [eq] at hh
    rwa [sum_const,nsmul_eq_mul] at hh
  have s₂ : |(((L v).filter late).card : ℝ) - (L v).card * (1/4)| ≤ 8 := by
    simpa only [if_true,sum_const,nsmul_eq_mul] using hz v
  have h₀ : ((arrivals C v).filter early).card + (L v).card = (arrivals C v).card :=
    filter_card_add_filter_neg_card_eq_card early
  have h₂ := filter_card_add_filter_neg_card_eq_card (s := L v) late
  have hd : ((arrivals C v).card : ℝ) ≤ 2 * k := by exact_mod_cast h.arrive v
  have eq {a n c : ℕ} (ht : a + n = c) : (a : ℝ) + n = c := by exact_mod_cast ht
  replace h₀ := eq h₀
  replace h₂ := eq h₂
  have cast {a n : ℕ} (ht : a ≤ n + 2) : (a : ℝ) ≤ n + 2 := by exact_mod_cast ht
  have h0 := cast t₀
  have h1 := cast t₁
  have h2 := cast t₂
  obtain ⟨hl,hu⟩ := abs_le.mp s₀
  obtain ⟨hl',hu'⟩ := abs_le.mp s₂
  refine ⟨?_,?_,?_⟩
  · linarith only [h0,hu,hd]
  · linarith only [h1,h₂,hl',hl,h₀,hd]
  · linarith only [h2,hu',hl,h₀,hd]

end LinearArboricity.Separation
