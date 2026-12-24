import LinearArboricity.DenseUnmarked

/-! Residual problem at the beginning of v44 §5.3. Only the colors
of edges joining different layers remain to be assigned. -/

open scoped Classical
open Finset

namespace LinearArboricity.Dense.Template

universe u

variable {V : Type u} [Fintype V] {U : Finset V} {q m n : ℕ} [NeZero n] {H : SimpleGraph V}
  {F J K : Fin q → SimpleGraph V} {T I : Fin q → Finset V} {p : Fin q → V → V} {μ δ : ℝ}
  {f : Frame U q n} {ω : Placement n} {P : Finset (Cell n)} {g : Job n → Label n}

def between (H : SimpleGraph V) (f : Frame U q n) : SimpleGraph V where
  Adj x y := (interior H f.layers).Adj x y ∧ ¬ (insideLayer f H).Adj x y
  symm _ _ h := ⟨h.1.symm, fun h' => h.2 h'.symm⟩
  loopless _ h := h.1.ne rfl

structure Corrected (H : SimpleGraph V) (f : Frame U q n) (T I : Fin q → Finset V)
    (F J K : Fin q → SimpleGraph V) : Prop where
  inside : ∀ i, K i ≤ between H f
  unique : ∀ x y, (between H f).Adj x y ↔ ∃! i, (K i).Adj x y
  degrees : ∀ i, ∀ x ∈ U, (F i).degree x + (J i).degree x + (K i).degree x +
    weight (T i) (I i) x = 2
  connected : ∀ i, ∀ x ∈ U, 0 < (F i).degree x + (J i).degree x + (K i).degree x →
    ∃ t ∈ T i, (F i ⊔ (J i ⊔ K i)).Reachable x t

omit [NeZero n] in
lemma Corrected.joined_degree (hc : Corrected H f T I F J K)
    (hj : Partitions (insideLayer f H) J) (i : Fin q) (x : V) :
    (merged J K i).degree x = (J i).degree x + (K i).degree x := by
  have he : (merged J K i).neighborFinset x = (J i).neighborFinset x ∪ (K i).neighborFinset x := by
    ext y
    simp [merged, SimpleGraph.sup_adj]
  have hd : Disjoint ((J i).neighborFinset x) ((K i).neighborFinset x) := by
    apply Finset.disjoint_left.mpr
    intro y hy hz
    exact (hc.inside i ((K i).mem_neighborFinset x y |>.mp hz)).2
      (hj.2.1 i ((J i).mem_neighborFinset x y |>.mp hy))
  rw [← SimpleGraph.card_neighborFinset_eq_degree, he, card_union_of_disjoint hd]
  rfl

omit [NeZero n] in
theorem Corrected.adjusted (hc : Corrected H f T I F J K)
    (hj : Partitions (insideLayer f H) J) :
    Adjusted H U f.layers T I F (merged J K) := by
  have hs (i) : merged J K i ≤ interior H f.layers :=
    sup_le ((hj.2.1 i).trans (insideLayer_le f H)) (fun _ _ h => (hc.inside i h).1)
  refine ⟨hs, fun x y => ⟨?_, ?_⟩, ?_, ?_⟩
  · intro h
    by_cases hxy : (insideLayer f H).Adj x y
    · obtain ⟨i, hi, hu⟩ := (hj.2.2 x y).mp hxy
      refine ⟨i, .inl hi, fun j h' => ?_⟩
      exact hu j (h'.resolve_right fun hk => (hc.inside j hk).2 hxy)
    · obtain ⟨i, hi, hu⟩ := (hc.unique x y).mp ⟨h, hxy⟩
      refine ⟨i, .inr hi, fun j h' => ?_⟩
      exact hu j (h'.resolve_left fun hj' => hxy (hj.2.1 j hj'))
  · rintro ⟨i, hi, _⟩
    exact hs i hi
  · intro i x hx
    rw [hc.joined_degree hj, ← Nat.add_assoc]
    exact hc.degrees i x hx
  · intro i x hx hh
    rw [hc.joined_degree hj, ← Nat.add_assoc] at hh
    exact hc.connected i x hx hh

/-- Uniform input needed from the degree corrections and component merges. -/
def Residual : Prop :=
  ∃ μ δ : ℝ, 0 < μ ∧ μ ≤ 1 / 20 ∧ 0 < δ ∧ δ ≤ 1 / 20 ∧ 150000 * μ ≤ δ ^ 2 ∧
  ∃ N : ℕ, ∀ {V : Type u} [Fintype V] [Nonempty V]
    {m n q : ℕ} [NeZero n], N ≤ m →
    ∀ {H : SimpleGraph V} {U : Finset V} {T I : Fin q → Finset V}
      {p : Fin q → V → V} {f : Frame U q n} {F : Fin q → SimpleGraph V}
      {ω : Placement n} {P : Finset (Cell n)} {g : Job n → Label n},
      Prepared H U T I p m n μ f F → Balanced H f T I F m μ ω →
      Rerouted H f T I F ω m μ δ P g →
      ∃ K, Corrected H f T I F (internal H f T I F ω g) K

theorem balanced_of_residual (h : Residual.{u}) : BalancedAdjustment.{u} := by
  obtain ⟨μ, δ, hp, hs, hd, hd', hg, N, ha⟩ := h
  obtain ⟨L, hL⟩ := exists_nat_gt (2 / δ)
  refine ⟨μ, hp, hs, max N L, ?_⟩
  intro V fV nV m n q hn hm H U T I p f F ω hpre hb
  have hw : 2 ≤ δ * m :=
    ((div_lt_iff₀' hd).mp (hL.trans_le (Nat.cast_le.mpr (le_trans (le_max_right _ _) hm)))).le
  obtain ⟨P, g, hr⟩ := hb.reroute hpre.width ⟨hp, hd', hw, hg⟩
  obtain ⟨K, hK⟩ := ha (le_trans (le_max_left _ _) hm) hpre hb hr
  exact ⟨_, hK.adjusted (hr.partition hpre.coprime)⟩

theorem layouts_of_residual (h : Residual.{u}) : TemplateLayouts.{u} :=
  layouts_of_balanced (balanced_of_residual h)

theorem extension_of_residual (h : Residual.{u}) : DenseExtension.{u} :=
  extension_of_balanced (balanced_of_residual h)

end LinearArboricity.Dense.Template
