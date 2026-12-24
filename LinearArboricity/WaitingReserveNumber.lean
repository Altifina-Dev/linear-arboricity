import LinearArboricity.WaitingReservePaths
import LinearArboricity.WaitingReserveQuota

/-! Numbering the real positions and tags at a vertex. The unused
numbers are vacancies, so each local choice is a half of [2c]. -/

open Real Finset SimpleGraph
open scoped Classical

namespace LinearArboricity.Terminal.Project
open Payment Fragments Links Scale Body Scores Directions

variable {V I : Type*} [Fintype V] [Fintype I] {G : SimpleGraph V} {c : ℕ}
    {loc : I → V}

abbrev Half (c : ℕ) := {A : Finset (Fin (2*c)) // A.card = c}

lemma half_count (c : ℕ) : Fintype.card (Half c) ≤ 2^(2*c) := by
  have hh := Fintype.card_le_of_injective (Subtype.val : Half c → Finset (Fin (2*c)))
    Subtype.val_injective
  simpa only [Fintype.card_finset,Fintype.card_fin] using hh

lemma half_nonempty (c : ℕ) : Nonempty (Half c) := by
  obtain ⟨A,_,ha⟩ := exists_subset_card_eq (s := (univ : Finset (Fin (2*c))))
    (by rw [card_univ,Fintype.card_fin]; omega : c ≤ _)
  exact ⟨A,ha⟩

noncomputable def pile (loc : I → V) (x : V) := univ.filter fun i => loc i = x

omit [Fintype V] in
lemma pile_mem {i : I} {x : V} : i ∈ pile loc x ↔ loc i = x := by simp [pile]

noncomputable def positions (G : SimpleGraph V) (loc : I → V) (x : V) :=
  (G.neighborFinset x).disjSum (pile loc x)

def Space (G : SimpleGraph V) (loc : I → V) (c : ℕ) :=
  ∀ x, G.degree x + (pile loc x).card ≤ 2*c

structure Numbering (G : SimpleGraph V) (loc : I → V) (c : ℕ) where
  num : V → V ⊕ I → Fin (2*c)
  injective : ∀ x, Set.InjOn (num x) ↑(positions G loc x)

lemma Space.numbers (h : Space G loc c) (hc : 0 < c) : Nonempty (Numbering G loc c) := by
  have he (v) : ∃ f : V ⊕ I → Fin (2*c), Set.InjOn f ↑(positions G loc v) := by
    have hh : Fintype.card ↥(positions G loc v) ≤ Fintype.card (Fin (2*c)) := by
      rw [Fintype.card_coe,Fintype.card_fin,positions,card_disjSum,card_neighborFinset_eq_degree]
      exact h v
    obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le hh
    refine ⟨fun u => if h : u ∈ positions G loc v then f ⟨u,h⟩ else ⟨0,by omega⟩,?_⟩
    intro u hu w hw h
    change u ∈ positions G loc v at hu
    change w ∈ positions G loc v at hw
    dsimp only at h
    rw [dif_pos hu,dif_pos hw] at h
    exact congrArg Subtype.val (f.injective h)
  choose f hf using he
  exact ⟨f,hf⟩

namespace Numbering

variable (n : Numbering G loc c)

noncomputable def part (y : V → Bool × Half c) (i : I) :=
  decide (n.num (loc i) (.inr i) ∈ (y (loc i)).2.val)

noncomputable def side (y : V → Bool × Half c) (v u : V) :=
  decide (n.num v (.inl u) ∈ (y v).2.val)

lemma inl (x : V) : Set.InjOn (fun u => n.num x (.inl u)) ↑(G.neighborFinset x) :=
  fun _ hu _ hv he => Sum.inl.inj (n.injective x (inl_mem_disjSum.mpr hu)
    (inl_mem_disjSum.mpr hv) he)

lemma inr (x : V) : Set.InjOn (fun i => n.num x (.inr i)) ↑(pile loc x) :=
  fun _ hu _ hv he => Sum.inr.inj (n.injective x (inr_mem_disjSum.mpr hu)
    (inr_mem_disjSum.mpr hv) he)

end Numbering
end LinearArboricity.Terminal.Project
