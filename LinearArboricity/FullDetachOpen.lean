import LinearArboricity.FullListTheorem
import LinearArboricity.FullDetachRegular

/-! Theorem 2.1 requires that specific edges retain their colors.
Record the actual move of the selected list edges and its support. -/

open Finset SimpleGraph Real
open scoped Classical

namespace LinearArboricity.Cycles

universe u

variable {V W : Type u} [Fintype W]
  {G : SimpleGraph V} {H : SimpleGraph W} {A : Finset (Finset V)}
  {q n d : ℕ} {θ α : ℝ} {M M' B R : SimpleGraph W}
  {F : Fin q → SimpleGraph W} {r : Fin q}
  {L T : Fin n → SimpleGraph W} {f : V ↪ W}

lemma Lists.as_paths (h : Lists M T d α) (hM : IsLinearForest M) :
    PathLists M T d α := by
  refine ⟨hM,h.separate,?_,h.lower,fun j ↦ by exact_mod_cast h.upper j,h.atMostTwo,h.budget⟩
  have he (x) (hx : x ∈ M.support) : M.degree x = 1 := by
    obtain ⟨y,hy⟩ := hx
    have hh : 0 < M.degree x := card_pos.mpr ⟨y,(mem_neighborFinset _ _ _).mpr hy⟩
    exact Nat.le_antisymm (h.matching x) hh
  intro j x y hxy
  obtain ⟨hx,hy,hn⟩ := h.ends j x y hxy
  exact ⟨he x hx,he y hy,fun h' ↦ (reachable_matching h.matching
    (fun _ _ _ e ↦ e) h').elim hxy.ne hn⟩

theorem Host.open_preserving (h : Host G A d θ f H F r B M L)
    (a : Reserve f A θ M R M' L T) (ht : 0 < θ) (ht' : θ < 1 / 10)
    (hd : 2 ≤ log d) (choose : PathLists M' T d (θ / 5) →
      ∃ D, Pick T D ∧ IsLinearForest (M' ⊔ D)) :
    ∃ D, Partitions H (move F r D) ∧ D.support ⊆ M.support ∧
      ∀ U ∈ A, θ / 200 * U.card ≤ ((U.filter fun x ↦ (move F r D r).degree (f x) ≤ 1).card : ℝ) := by
  have hM : M' ≤ M := by rw [a.split]; exact le_sup_right
  have hl : IsLinearForest M' := h.receiver.mono (hM.trans (by rw [h.decompose]; exact le_sup_right))
  have trim := h.trim a
  obtain ⟨D,pick,forest⟩ := choose ((h.lists.trim hd ht ht' trim).as_paths hl)
  have subD : D ≤ H := by
    intro x y he
    obtain ⟨j, hj⟩ := pick.listed _ _ he
    exact h.inside j (a.subset j hj)
  have active : (M' ⊔ D).support ⊆ M'.support := by
    rintro x ⟨y, he⟩
    rcases (sup_adj _ _ _ _).mp he with hm | hd'
    · exact ⟨y, hm⟩
    obtain ⟨j, hj⟩ := pick.listed _ _ hd'
    exact (trim.ends j x y hj).1
  have hR : R ≤ M := by rw [a.split]; exact le_sup_left
  have sep : Disjoint (B ⊔ R).support (M' ⊔ D).support := by
    apply Set.disjoint_left.mpr
    rintro x ⟨y, he⟩ hx
    rcases (sup_adj _ _ _ _).mp he with hb | hr
    · exact Set.disjoint_left.mp h.separate ⟨y, hb⟩ (support_mono hM (active hx))
    · exact Set.disjoint_left.mp a.separate ⟨y, hr⟩ (active hx)
  have heq : F r = (B ⊔ R) ⊔ M' := by rw [h.decompose, a.split, sup_assoc]
  have hb : IsLinearForest (B ⊔ R) := h.receiver.mono (by rw [heq]; exact le_sup_left)
  have heq' : F r ⊔ D = B ⊔ R ⊔ (M' ⊔ D) := by rw [heq,sup_assoc]
  have hr : IsLinearForest (F r ⊔ D) := heq'.symm ▸ hb.disjoint_sup forest sep
  refine ⟨D,move_partition h.sub h.unique subD hr h.degree ?_,
    (support_mono (show D ≤ M' ⊔ D from le_sup_right)).trans (active.trans (support_mono hM)),?_⟩
  · intro i hi x p hp
    obtain ⟨j, hj⟩ := h.covers i hi x p hp
    obtain ⟨e, ⟨he, heD⟩, _⟩ := pick.unique j
    exact ⟨e, hj e (edgeSet_mono (a.subset j) he), heD⟩
  · intro U hU
    refine (a.many U hU).trans (Nat.cast_le.mpr (card_le_card ?_))
    intro x hx
    obtain ⟨hxu, hxr⟩ := mem_filter.mp hx
    have hn := Set.disjoint_right.mp h.separate (support_mono hR hxr)
    have hdeg : R.degree (f x) ≤ 1 := (degree_le_of_le hR).trans (h.matching _)
    have ho : f x ∉ (M' ⊔ D).support := fun ha ↦
      Set.disjoint_left.mp a.separate hxr (active ha)
    refine mem_filter.mpr ⟨hxu,?_⟩
    rw [move,if_pos rfl,heq',degree_sup_of_untouched (f x) ho,
      sup_comm,degree_sup_of_untouched (f x) hn]
    exact hdeg

end LinearArboricity.Cycles
