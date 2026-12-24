import LinearArboricity.CutTestPortLocal
import LinearArboricity.PaymentTogether

/-! The cancellation and deletion hypotheses from the actual scheduled payments. -/

open Finset SimpleGraph Real
open scoped Classical

namespace LinearArboricity.Payment.Chosen

open Body Scale Job Cut Cut.Draw

universe u

variable {V : Type u} [Fintype V] {I : Type*} [Fintype I] {d k r : ℕ}
    {q t ε K ι : ℝ} {M : SimpleGraph V} {X : Finset V}
    {T : I → Payment.Task V k} {U : Finset (Finset V)}
    {p : ∀ i, Plan (T i)} {x : Job p → V × V}

lemma unpaid (h : Chosen T d r q t ε K ι X M U p x) (j : I) :
    Cut.Draw.Payment (T j).Q (unused p x j) :=
  ⟨fun _ _ he ↦ he.1,h.deleted j⟩

lemma filtered_cost (h : Chosen T d r q t ε K ι X M U p x) (i : I) (j : Fin k)
    (A : Finset V) (v : V) (S : Finset ↥A) (hs : ∀ u ∈ S, (T i).Q.Adj v u) :
    ∑ u ∈ S, (((T i).tag j u : ℝ) - tokens p x i j u) ≤ t / L4 d := by
  let g (u : V) := ((T i).tag j u : ℝ) - tokens p x i j u
  have hh : S.image Subtype.val ⊆ (T i).Q.neighborFinset v := by
    intro u hu
    obtain ⟨u,hv,rfl⟩ := mem_image.mp hu
    exact (mem_neighborFinset _ _ _).mpr (hs u hv)
  have he : ∑ u ∈ S, g u = ∑ u ∈ S.image Subtype.val, g u :=
    (sum_image Subtype.val_injective.injOn).symm
  exact he.le.trans ((sum_le_sum_of_subset_of_nonneg hh (fun u _ _ ↦ sub_nonneg.mpr
    (Nat.cast_le.mpr (h.available i j u).1))).trans (h.pool_neighbors i j v))

variable {Z F : Type*} {R : V → Finset Z} {W : Finset V} {L : V → Finset F}
    {f : Z → Bool} {hgt : ℝ}

lemma marked (h : Chosen T d r q t ε K ι X M U p x) (i : I) (j : Fin k)
    (hc : ∀ v, (R v).card = tokens p x i j v)
    (hd : ∀ v w z, z ∈ R v → z ∈ R w → v = w)
    (hl : Cells L)
    (he : ∀ v, mark R f v ≤ (L v).card)
    (hm : ∀ v, ∑ u ∈ (T i).Q.neighborFinset v, (((L u).card : ℝ) - mark R f u) ≤ 16*t/hgt)
    {A : Type*} (S : A → Finset ↥W) (v : A → V) (hs : ∀ a, ∀ u ∈ S a, (T i).Q.Adj (v a) u) :
    Marked (fun u : W ↦ (T i).tag j u) (fun u ↦ R u) (fun u ↦ L u) f S d t hgt := by
  refine ⟨⟨fun u ↦ ?_,fun u w z hu hw ↦ Subtype.ext (hd _ _ z hu hw)⟩,
    ⟨fun u ↦ hl.rows u,fun u w z hu hw ↦ Subtype.ext (hl.separate _ _ z hu hw)⟩,fun u ↦ ?_,
    fun a ↦ ?_,fun u ↦ he u,fun a ↦ ?_⟩
  · rw [hc]
    exact (h.available i j _).1.trans (h.available i j _).2
  · rw [hc]
    exact (h.available i j _).1
  · simp only [hc]
    exact h.filtered_cost i j W (v a) (S a) (hs a)
  · let g (u : V) := ((L u).card : ℝ) - mark R f u
    have hh : (S a).image Subtype.val ⊆ (T i).Q.neighborFinset (v a) := by
      intro u hu
      obtain ⟨u,hv,rfl⟩ := mem_image.mp hu
      exact (mem_neighborFinset _ _ _).mpr (hs a u hv)
    have hv : ∑ u ∈ S a, g u = ∑ u ∈ (S a).image Subtype.val, g u :=
      (sum_image Subtype.val_injective.injOn).symm
    exact hv.le.trans ((sum_le_sum_of_subset_of_nonneg hh (fun u _ _ ↦ sub_nonneg.mpr
      (he u))).trans (hm (v a)))

end LinearArboricity.Payment.Chosen

/-!
A stage has the prescribed token multiplicities at the vertices. Only
unmatched tokens contribute to the differences between final port counts
and initial marks. They have two required totals, at a vertex and in a
pool neighborhood.
-/

namespace LinearArboricity.Payment.Chosen

open Body Scale Job Cut Cut.Draw Cut.Join

universe u

variable {V : Type u} [Fintype V] {I : Type*} [Fintype I] {d k r : ℕ}
    {q t ε K ι : ℝ} {M : SimpleGraph V} {X : Finset V}
    {T : I → Payment.Task V k} {U : Finset (Finset V)}
    {p : ∀ i, Plan (T i)} {x : Job p → V × V}

variable {Z : Type*} {F : Fin k → Type*} [∀ j, Fintype (F j)]
    {c : ∀ j, F j → I} {loc : ∀ j, F j → V} {b : ∀ j, F j → Bool}
    {R : I → Fin k → V → Finset Z} {f : Z → Bool} {hgt D : ℝ}

noncomputable def copies (c : ∀ j, F j → I) (loc : ∀ j, F j → V)
    (i : I) (j : Fin k) (v : V) :=
  univ.filter (fun u : Group c i j ↦ loc j u = v)

structure Outcomes (p : ∀ i, Plan (T i)) (x : Job p → V × V) (d : ℕ) (D t hgt : ℝ)
    (c : ∀ j, F j → I) (loc : ∀ j, F j → V) (b : ∀ j, F j → Bool)
    (R : I → Fin k → V → Finset Z) (f : Z → Bool) : Prop where
  sites : ∀ i j, Located (atLabel c loc i j) (groupSide c b i j) (T i).A (T i).B
  count : ∀ i j v, (R i j v).card = tokens p x i j v
  unique : ∀ i j v w z, z ∈ R i j v → z ∈ R i j w → v = w
  kept : ∀ i j v, mark (R i j) f v ≤ (copies c loc i j v).card
  extras : ∀ i j v, ∑ u ∈ (T i).Q.neighborFinset v,
    (((copies c loc i j u).card : ℝ) - mark (R i j) f u) ≤ 16*t/hgt
  vertex : ∀ i v, ∑ j, (((copies c loc i j v).card : ℝ) - mark (R i j) f v) ≤ tau d^2 * k / 2
  together : Together R f (fun i ↦ (T i).Q) d k
  test : ∀ i j A B, (A = (T i).A ∧ B = (T i).B) ∨ (A = (T i).B ∧ B = (T i).A) →
    let W := array (T i).Q A B (share d (T i).J) t
    let n := testRange (T i).J d t
    Branch W (L3 d^9) t n (fun v ↦ share d (T i).J v)
      (fun v ↦ ((T i).tag j v : ℝ)/2) (4/D) ∧
    Passed (fun v : A ↦ R i j v) W (L3 d^9) t (tau d) (2*tau d) n f

lemma Outcomes.few (o : Outcomes p x d D t hgt c loc b R f) :
    FewAdded c loc R f d k := by
  intro i v
  let S := added c loc R f i v
  let a j := ((copies c loc i j v).card : ℝ) - mark (R i j) f v
  have hh (j) (hj : j ∈ S) : (1:ℝ) ≤ a j := by
    obtain ⟨_,⟨u,hu⟩,hn⟩ := mem_filter.mp hj
    have hc : 0 < (copies c loc i j v).card :=
      card_pos.mpr ⟨u,mem_filter.mpr ⟨mem_univ _,hu⟩⟩
    have he : (R i j v).filter (fun z ↦ f z) = ∅ := by
      exact eq_empty_iff_forall_notMem.mpr fun z hz ↦ hn ⟨z,mem_filter.mp hz⟩
    unfold a mark
    rw [he,card_empty,Nat.cast_zero,sub_zero]
    exact_mod_cast hc
  have he : (S.card : ℝ) = ∑ _j ∈ S, (1:ℝ) := by simp
  exact he.le.trans ((sum_le_sum hh).trans ((sum_le_sum_of_subset_of_nonneg (subset_univ _)
    (fun j _ _ ↦ sub_nonneg.mpr (o.kept i j v))).trans (o.vertex i v)))

lemma Outcomes.stage (o : Outcomes p x d D t hgt c loc b R f)
    (h : Chosen T d r q t ε K ι X M U p x) :
    StagePorts (fun i ↦ (T i).J) (fun i ↦ (T i).Q) (fun i ↦ (T i).A) (fun i ↦ (T i).B)
      c b loc (fun i ↦ (T i).tag) R f d D t hgt := by
  have hh i j (A B : Finset V)
      (ha : (A = (T i).A ∧ B = (T i).B) ∨ (A = (T i).B ∧ B = (T i).A)) :
      Steps (T i).J (rows (atLabel c loc i j) A)
        (array (T i).Q A B (share d (T i).J) t)
        (fun v ↦ (T i).tag j v) (fun v ↦ R i j v) f d D t hgt := by
    have hl : Cells (copies c loc i j) := by
      refine ⟨(o.sites i j).bound,fun u v z hu hv ↦ ?_⟩
      exact (mem_filter.mp hu).2.symm.trans (mem_filter.mp hv).2
    obtain ⟨hb,hf⟩ := o.test i j A B ha
    refine ⟨hb,hf,h.marked i j (o.count i j) (o.unique i j) hl (o.kept i j) (o.extras i j)
      _ (fun u : B ↦ (u:V)) ?_⟩
    intro v u hu
    by_contra hn
    exact (mem_filter.mp hu).2 (by rw [array,if_neg (fun he ↦ hn he.symm)])
  refine ⟨o.sites,fun i j ↦ hh i j _ _ (.inl ⟨rfl,rfl⟩),fun i j ↦ ?_⟩
  rw [array_swap]
  exact hh i j _ _ (.inr ⟨rfl,rfl⟩)

end LinearArboricity.Payment.Chosen

/-!
Rejoining all colors, with the unused pools specified by the payment
output. No degree, expansion or orientation premise refers to ports.
-/

namespace LinearArboricity.Payment.Chosen

open Body Scale Job Cut Cut.Draw Cut.Join

universe u

variable {V : Type u} [Fintype V] {I : Type*} [Fintype I] {d k r : ℕ}
    {q t ε K ι : ℝ} {M : SimpleGraph V} {X : Finset V}
    {T : I → Payment.Task V k} {U : Finset (Finset V)}
    {p : ∀ i, Plan (T i)} {x : Job p → V × V}

variable {Z : Type*} {F : Fin k → Type*} [∀ j, Fintype (F j)]
    {c : ∀ j, F j → I} {loc : ∀ j, F j → V} {b : ∀ j, F j → Bool}
    {R : I → Fin k → V → Finset Z} {f : Z → Bool} {hgt D : ℝ} {P : ∀ j, F j → F j}

theorem rejoin (h : Chosen T d r q t ε K ι X M U p x) (o : Outcomes p x d D t hgt c loc b R f)
    (hp : ∀ j, Pairing (P j)) (he : ∀ j, BalancedPorts (c j) (b j))
    (g : Growth 60000000 d) (g' : Growth 3000 d) (hi : k ≤ d)
    (ht : 0 < t) (hk : k ≤ 2*t) (ht' : L4 d ≤ t)
    (hK : L3 d^45 ≤ D) (hh : L3 d^60 ≤ hgt)
    (s : ∀ i, PoolStart (T i).J (T i).Q (T i).A (T i).B d t)
    (hu : ∀ i j u v, (T i).Q.Adj u v → (T j).Q.Adj u v → i = j) :
    ∃ B, Replacement P B c b loc (unused p x) := by
  have ha i := (h.inputs.data i).toShape
  exact replace_stage hp he g g' h.inputs.large.regular (by simpa using hi)
    ht hk (Nat.cast_nonneg _) ht' hK hh (fun i ↦ (ha i).expander) (fun i ↦ (ha i).bounded)
    (fun i ↦ (ha i).left_sub) (fun i ↦ (ha i).right_sub) s (o.stage h)
    (o.together.coincidences o.few) h.unpaid hu

end LinearArboricity.Payment.Chosen
