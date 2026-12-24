import LinearArboricity.ClearPairs

/-!
Translate a three-round schedule to pairs of edges still present
in a child. If only one partner survives it needs no prescription.
-/

open Finset SimpleGraph Real
open scoped Classical

namespace LinearArboricity.Separation

universe u

variable {V : Type u} [Fintype V] {H D : SimpleGraph V} {R C : V → Finset V}
    {f : V → Fin 3} {i : Fin 3} {k z : ℕ} {x y : V}

noncomputable def attached (R : V → Finset V) (x : V) :=
  univ.filter fun y => y ∈ R x ∨ x ∈ R y

structure Request (H : SimpleGraph V) (R : V → Finset V) (k : ℕ) : Prop where
  size : ∀ x, (R x).card = 0 ∨ (R x).card = 2
  sub : ∀ x, R x ⊆ H.neighborFinset x
  separate : ∀ x y, y ∈ R x → x ∉ R y
  load : ∀ x, ((attached R x).card:ℝ) ≤ 3*(k:ℝ)/2 + 2

noncomputable def request (H : SimpleGraph V) (C : V → Finset V)
    (f : V → Fin 3) (i : Fin 3) (x : V) :=
  if f x = i ∧ (H.neighborFinset x ∩ C x).card = 2 then H.neighborFinset x ∩ C x else ∅

theorem mem_request (h : y ∈ request H C f i x) :
    y ∈ H.neighborFinset x ∧ y ∈ C x ∧ f x = i := by
  unfold request at h
  split at h
  · rename_i he
    exact ⟨(mem_inter.mp h).1,(mem_inter.mp h).2,he.1⟩
  · exact (notMem_empty _ h).elim

theorem ThreeRounds.request (h : ThreeRounds C z f) (H : SimpleGraph V) {i : Fin 3}
    (hk : z = 2^i.val*k) : Request H (request H C f i) k := by
  refine ⟨?_,fun _ _ he => (mem_request he).1,?_,?_⟩
  · intro x
    unfold Separation.request
    split
    · rename_i ha
      exact Or.inr ha.2
    · exact Or.inl rfl
  · intro x y he hf
    obtain ⟨_,he,hx⟩ := mem_request he
    obtain ⟨_,hf,hy⟩ := mem_request hf
    exact h.1 x (mem_univ _) y (mem_univ _) (mem_filter.mpr ⟨he,hf⟩) (hx.trans hy.symm)
  · intro x
    have hh : attached (Separation.request H C f i) x ⊆ prescribed C f x i := by
      intro y hy
      refine mem_filter.mpr ⟨mem_univ _,?_⟩
      rcases (mem_filter.mp hy).2 with hy|hy
      · exact Or.inr (mem_request hy).2
      · exact Or.inl (mem_request hy).2
    refine (Nat.cast_le.mpr (card_le_card hh)).trans ((h.2 x i).trans ?_)
    rw [cap,hk,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
    exact le_of_eq (by field_simp)

theorem request_deals (hc : ∀ x, (C x).card ≤ 2) (hs : D ≤ H)
    (hd : ∀ x, (D.neighborFinset x ∩ request H C f i x).card ≤ 1) : Deals C f i D := by
  intro x hx
  have hh : D.neighborFinset x ⊆ H.neighborFinset x :=
    fun _ he => (mem_neighborFinset _ _ _).mpr (hs ((mem_neighborFinset _ _ _).mp he))
  by_cases hn : (H.neighborFinset x ∩ C x).card = 2
  · refine (card_le_card ?_).trans (hd x)
    rw [request,if_pos ⟨hx,hn⟩]
    exact fun _ h => mem_inter.mpr ⟨(mem_inter.mp h).1,
      mem_inter.mpr ⟨hh (mem_inter.mp h).1,(mem_inter.mp h).2⟩⟩
  · refine (card_le_card (inter_subset_inter hh (Subset.refl (C x)))).trans ?_
    have ht : (H.neighborFinset x ∩ C x).card ≤ 2 := (card_le_card inter_subset_right).trans (hc x)
    omega

end LinearArboricity.Separation
