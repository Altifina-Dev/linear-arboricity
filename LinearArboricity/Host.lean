import LinearArboricity.Lists

/-! Composition in §4 for the case without detachable edges. -/

open Finset SimpleGraph Real
open scoped Classical

namespace LinearArboricity.Cycles

universe u w

variable {V : Type u} [Fintype V] {W : Type w} [Fintype W]
  {G : SimpleGraph V} {H : SimpleGraph W} {A : Finset (Finset V)}
  {q n d : ℕ} {θ ρ : ℝ} {M B R D : SimpleGraph W}
  {F : Fin q → SimpleGraph W} {r : Fin q}
  {L T : Fin n → SimpleGraph W} {f : V ↪ W}

/-- The output used from Theorem 4.2 for no detachable edges. The lists
are indexed once, regardless of starting point or direction of a cycle.
For the deduction, it suffices that every cycle contains an entire list. -/
structure Host (G : SimpleGraph V) (A : Finset (Finset V)) (d : ℕ) (θ : ℝ)
    (f : V ↪ W) (H : SimpleGraph W) (F : Fin q → SimpleGraph W) (r : Fin q)
    (B M : SimpleGraph W) (L : Fin n → SimpleGraph W) : Prop where
  copy : G ≤ H.comap f
  sub : ∀ i, F i ≤ H
  unique : ∀ x y, H.Adj x y → ∃! i, (F i).Adj x y
  receiver : IsLinearForest (F r)
  decompose : F r = B ⊔ M
  separate : Disjoint B.support M.support
  matching : ∀ x, M.degree x ≤ 1
  coverage : ∀ U ∈ A, 9 / 10 * (U.card : ℝ) ≤
    ((U.filter fun x => f x ∈ M.support).card : ℝ)
  degree : ∀ i, i ≠ r → ∀ v, (F i).degree v ≤ 2
  lists : Budget L d θ
  inside : ∀ j, L j ≤ H
  ends : ∀ j x y, (L j).Adj x y → x ∈ M.support ∧ y ∈ M.support ∧ ¬M.Adj x y
  covers : ∀ i, i ≠ r → ∀ v (p : (F i).Walk v v), p.IsCycle →
    ∃ j, ∀ e ∈ (L j).edgeSet, e ∈ p.edges

/-- All reservation conditions before the application of Theorem 4.1.
R consists of reserved edges and M' of the remaining matching edges. -/
structure Reserve (f : V ↪ W) (A : Finset (Finset V)) (θ : ℝ)
    (M R M' : SimpleGraph W) (L T : Fin n → SimpleGraph W) : Prop where
  split : M = R ⊔ M'
  separate : Disjoint R.support M'.support
  many : ∀ U ∈ A, θ / 200 * U.card ≤ ((U.filter fun x => f x ∈ R.support).card : ℝ)
  subset : ∀ j, T j ≤ L j
  avoid : ∀ j x y, (T j).Adj x y → x ∉ R.support
  retained : ∀ j, (1 - θ / 20) * (L j).edgeFinset.card ≤ ((T j).edgeFinset.card : ℝ)

variable {M' : SimpleGraph W}

omit [Fintype V] in
theorem Host.trim (h : Host G A d θ f H F r B M L) (a : Reserve f A θ M R M' L T) :
    Trimming M' L T θ := by
  have hm : M' ≤ M := by rw [a.split]; exact le_sup_right
  refine ⟨fun x => (degree_le_of_le hm).trans (h.matching x), a.subset, ?_, a.retained⟩
  have tip (j x y) (e : (T j).Adj x y) : x ∈ M'.support := by
    obtain ⟨z, hz⟩ := (h.ends j x y (a.subset j e)).1
    change M.Adj x z at hz
    rw [a.split, sup_adj] at hz
    exact ⟨z, hz.resolve_left (fun h' => a.avoid j x y e ⟨z, h'⟩)⟩
  intro j x y e
  exact ⟨tip j x y e, tip j y x e.symm, fun h' => (h.ends j x y (a.subset j e)).2.2 (hm h')⟩

theorem Host.open_cycles (h : Host G A d θ f H F r B M L)
    (a : Reserve f A θ M R M' L T) (ht : 0 < θ) (ht' : θ < 1 / 10)
    (hd : 2 ≤ log d) (choose : ChooseLists W d (θ / 5)) :
    ∃ (P : Fin q → SimpleGraph V) (r : Fin q), Partitions G P ∧ Receiver (P r) A θ := by
  have trim := h.trim a
  obtain ⟨D, pick, forest⟩ := choose n M' T (h.lists.trim hd ht ht' trim)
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
  have hM : M' ≤ M := by rw [a.split]; exact le_sup_right
  have sep : Disjoint (B ⊔ R).support (M' ⊔ D).support := by
    apply Set.disjoint_left.mpr
    rintro x ⟨y, he⟩ hx
    rcases (sup_adj _ _ _ _).mp he with hb | hr
    · exact Set.disjoint_left.mp h.separate ⟨y, hb⟩ (support_mono hM (active hx))
    · exact Set.disjoint_left.mp a.separate ⟨y, hr⟩ (active hx)
  have heq : F r = (B ⊔ R) ⊔ M' := by rw [h.decompose, a.split, sup_assoc]
  refine finish_opening f h.copy F r (B ⊔ R) M' D h.sub h.unique h.degree h.receiver heq
    sep ?_ subD forest ?_
  · intro U hU
    refine (a.many U hU).trans (Nat.cast_le.mpr (card_le_card ?_))
    intro x hx
    obtain ⟨hxu, hxr⟩ := mem_filter.mp hx
    have hn := Set.disjoint_right.mp h.separate (support_mono hR hxr)
    have hdeg : R.degree (f x) ≤ 1 := (degree_le_of_le hR).trans (h.matching _)
    refine mem_filter.mpr ⟨hxu, ?_, fun ha => Set.disjoint_left.mp a.separate hxr (active ha)⟩
    rw [sup_comm, degree_sup_of_untouched (f x) hn]
    exact hdeg
  · intro i hi x p hp
    obtain ⟨j, hj⟩ := h.covers i hi x p hp
    obtain ⟨e, ⟨he, heD⟩, _⟩ := pick.unique j
    exact ⟨e, hj e (edgeSet_mono (a.subset j) he), heD⟩

end LinearArboricity.Cycles
