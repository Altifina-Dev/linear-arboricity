import LinearArboricity.CutTestPortLocal

/-!
The actual triples in §11.2.1, before the independent choice of ports.
The matching M records the two ends of each old path. A path with a
single vertex has two distinct ends at the same location.
-/

open Finset SimpleGraph Real
open scoped Classical

namespace LinearArboricity.Cycles.StageRanks

open Nibble Sampling LocalLemma Ranks

attribute [local instance 2500] pointDec rankDec

universe u

variable {V : Type u} [Fintype V] {I C Y : Type*} [Fintype C]
    {M : SimpleGraph V} {R : I → C → Y → Finset V}
    {n : ℕ} {a : Fin n → I} {l r : Fin n → Y}

structure Sites (M : SimpleGraph V) (R : I → C → Y → Finset V) : Prop where
  mate : ∀ x, M.degree x ≤ 1
  support : ∀ i c u, ∀ x ∈ R i c u, x ∈ M.support
  bound : ∀ i c u, (R i c u).card ≤ 2
  unique : ∀ i c u j b v x, x ∈ R i c u → x ∈ R j b v → i = j ∧ c = b ∧ u = v

structure Labels (a : Fin n → I) (l r : Fin n → Y) : Prop where
  distinct : ∀ j, l j ≠ r j
  unique : ∀ j k, a j = a k → s(l j,r j) = s(l k,r k) → j = k

def connects (R : I → C → Y → Finset V) (i : I) (u v : Y) (x y : V) :=
  ∃ c, x ∈ R i c u ∧ y ∈ R i c v

def pairs (M : SimpleGraph V) (R : I → C → Y → Finset V) (i : I) (u v : Y) :
    SimpleGraph V where
  Adj x y := x ≠ y ∧ ¬M.Adj x y ∧ (connects R i u v x y ∨ connects R i u v y x)
  symm _ _ h := ⟨h.1.symm,fun he ↦ h.2.1 he.symm,h.2.2.symm⟩
  loopless _ h := h.1 rfl

def candidate (M : SimpleGraph V) (R : I → C → Y → Finset V)
    (a : Fin n → I) (l r : Fin n → Y) (j : Fin n) :=
  pairs M R (a j) (l j) (r j)

variable {i : I} {u v : Y} {c : C} {x y : V}

omit [Fintype C] in
lemma Sites.distinct (b : Sites M R) (hne : u ≠ v) (hx : x ∈ R i c u) (hy : y ∈ R i c v) :
    x ≠ y := by
  rintro rfl
  exact hne (b.unique _ _ _ _ _ _ _ hx hy).2.2

omit [Fintype V] [Fintype C] in
lemma flip (M : SimpleGraph V) (R : I → C → Y → Finset V) (i : I) (u v : Y) :
    pairs M R i u v = pairs M R i v u := by
  ext x y
  have he (x y) : connects R i u v x y ↔ connects R i v u y x :=
    exists_congr fun _ ↦ and_comm
  change (_ ∧ _ ∧ (connects R i u v x y ∨ connects R i u v y x)) ↔
    (_ ∧ _ ∧ (connects R i v u x y ∨ connects R i v u y x))
  rw [he x y,he y x,or_comm]

omit [Fintype C] in
lemma Sites.edge (b : Sites M R) (hne : u ≠ v) (hx : x ∈ R i c u) :
    (pairs M R i u v).Adj x y ↔ y ∈ R i c v ∧ ¬ M.Adj x y := by
  constructor
  · rintro ⟨_,hh,⟨d,h₁,h₂⟩ | ⟨d,h₁,h₂⟩⟩
    · obtain rfl : c = d := (b.unique _ _ _ _ _ _ _ hx h₁).2.1
      exact ⟨h₂,hh⟩
    · exact (hne (b.unique _ _ _ _ _ _ _ hx h₂).2.2).elim
  · rintro ⟨hy,hh⟩
    exact ⟨b.distinct hne hx hy,hh,Or.inl ⟨c,hx,hy⟩⟩

omit [Fintype C] in
lemma Sites.neighbors (b : Sites M R) (hne : u ≠ v) (hx : x ∈ R i c u) :
    (pairs M R i u v).neighborFinset x = R i c v \ M.neighborFinset x := by
  ext y
  rw [mem_neighborFinset,b.edge hne hx,mem_sdiff,mem_neighborFinset]

omit [Fintype C] in
lemma Sites.for_end (b : Sites M R) (hne : u ≠ v) (hx : x ∈ R i c u) :
    (pairs M R i u v).degree x ≤ 2 := by
  rw [← card_neighborFinset_eq_degree,b.neighbors hne hx]
  exact (card_le_card sdiff_subset).trans (b.bound _ _ _)

omit [Fintype C] in
lemma Sites.degree (b : Sites M R) (hne : u ≠ v) (i : I) (x : V) :
    (pairs M R i u v).degree x ≤ 2 := by
  rcases Nat.eq_zero_or_pos ((pairs M R i u v).degree x) with h | h
  · omega
  rw [← card_neighborFinset_eq_degree] at h
  obtain ⟨y,hy⟩ := card_pos.mp h
  have he := (mem_neighborFinset _ _ _).mp hy
  rcases he.2.2 with ⟨c,hx,_⟩ | ⟨c,_,hx⟩
  · exact b.for_end hne hx
  · rw [flip M R i u v]
    exact b.for_end hne.symm hx

omit [Fintype C] in
lemma Sites.ends (b : Sites M R) (he : (pairs M R i u v).Adj x y) :
    x ∈ M.support ∧ y ∈ M.support ∧ ¬ M.Adj x y := by
  rcases he.2.2 with ⟨c,hx,hy⟩ | ⟨c,hy,hx⟩ <;>
    exact ⟨b.support _ _ _ _ hx,b.support _ _ _ _ hy,he.2.1⟩

omit [Fintype C] in
lemma Sites.separate (b : Sites M R) (ha : Labels a l r) :
    Pairwise fun i j ↦ Disjoint (candidate M R a l r i).edgeSet (candidate M R a l r j).edgeSet := by
  intro i j hij
  refine Set.disjoint_left.mpr ?_
  intro e h₁ h₂
  induction e using Sym2.inductionOn with
  | _ x y =>
    have h₃ : (candidate M R a l r i).Adj x y := h₁
    have h₄ : (candidate M R a l r j).Adj x y := h₂
    rcases h₃.2.2 with ⟨d,hx,hy⟩ | ⟨d,hy,hx⟩ <;>
      rcases h₄.2.2 with ⟨c,hx',hy'⟩ | ⟨c,hy',hx'⟩ <;>
      have xx := b.unique _ _ _ _ _ _ _ hx hx' <;>
      have yy := b.unique _ _ _ _ _ _ _ hy hy' <;>
      refine hij (ha.unique i j xx.1 (Sym2.eq_iff.mpr ?_)) <;>
      first | exact Or.inl ⟨xx.2.2,yy.2.2⟩ | exact Or.inl ⟨yy.2.2,xx.2.2⟩ |
              exact Or.inr ⟨xx.2.2,yy.2.2⟩ | exact Or.inr ⟨yy.2.2,xx.2.2⟩

end LinearArboricity.Cycles.StageRanks

/-!
Counting label degrees by ordered pairs at the two ends of the edge.
Only colors in which the old matching pairs the two ends can cause a loss.
-/

namespace LinearArboricity.Cycles.StageRanks

open Nibble Sampling LocalLemma Ranks

attribute [local instance 2500] pointDec rankDec

universe u

variable {V : Type u} [Fintype V] {I C Y : Type*} [Fintype C]
    {M : SimpleGraph V} {R : I → C → Y → Finset V} {i : I} {u v : Y}

noncomputable def linksAt (M : SimpleGraph V) (R : I → C → Y → Finset V)
    (i : I) (u v : Y) (c : C) :=
  ((R i c u ×ˢ R i c v).filter fun z ↦ ¬ M.Adj z.1 z.2).image Sym2.mk

noncomputable def clashes (M : SimpleGraph V) (R : I → C → Y → Finset V)
    (i : I) (u v : Y) :=
  univ.filter fun c ↦ ∃ x ∈ R i c u, ∃ y ∈ R i c v, M.Adj x y

noncomputable def joint (R : I → C → Y → Finset V) (i : I) (u v : Y) :=
  ∑ c, ((R i c u).card : ℝ) * (R i c v).card

omit [Fintype C] in
lemma Sites.same (b : Sites M R) (hne : u ≠ v) {c d : C} {x y : V × V}
    (hx : x ∈ R i c u ×ˢ R i c v) (hy : y ∈ R i d u ×ˢ R i d v)
    (he : Sym2.mk x = Sym2.mk y) : c = d ∧ x = y := by
  obtain ⟨hl,hr⟩ := mem_product.mp hx
  obtain ⟨hl',hr'⟩ := mem_product.mp hy
  rcases Sym2.eq_iff.mp he with he | he
  · exact ⟨(b.unique _ _ _ _ _ _ _ hl (he.1.symm ▸ hl')).2.1,Prod.ext he.1 he.2⟩
  · exact (hne (b.unique _ _ _ _ _ _ _ hl (he.1.symm ▸ hr')).2.2).elim

lemma Sites.edge_union (b : Sites M R) (hne : u ≠ v) (i : I) :
    (pairs M R i u v).edgeFinset = univ.biUnion (linksAt M R i u v) := by
  ext e
  constructor
  · intro he
    induction e using Sym2.inductionOn with
    | _ x y =>
      have h : (pairs M R i u v).Adj x y := mem_edgeFinset.mp he
      rcases h.2.2 with ⟨c,hx,hy⟩ | ⟨c,hy,hx⟩
      · exact mem_biUnion.mpr ⟨c,mem_univ _,mem_image.mpr ⟨(x,y),
          mem_filter.mpr ⟨mem_product.mpr ⟨hx,hy⟩,h.2.1⟩,rfl⟩⟩
      · exact mem_biUnion.mpr ⟨c,mem_univ _,mem_image.mpr ⟨(y,x),
          mem_filter.mpr ⟨mem_product.mpr ⟨hy,hx⟩,fun e ↦ h.2.1 e.symm⟩,Sym2.eq_swap⟩⟩
  · intro he
    obtain ⟨c,_,hc⟩ := mem_biUnion.mp he
    obtain ⟨⟨x,y⟩,hz,rfl⟩ := mem_image.mp hc
    obtain ⟨h₁,h₂⟩ := mem_filter.mp hz
    obtain ⟨hx,hy⟩ := mem_product.mp h₁
    exact mem_edgeFinset.mpr ((b.edge hne hx).mpr ⟨hy,h₂⟩)

lemma Sites.count_label (b : Sites M R) (hne : u ≠ v) (i : I) :
    |((pairs M R i u v).edgeFinset.card : ℝ) - joint R i u v| ≤
      4 * (clashes M R i u v).card := by
  have hd : (univ : Finset C).toSet.PairwiseDisjoint (linksAt M R i u v) := by
    intro c _ d _ hn
    refine disjoint_left.mpr ?_
    intro e he hf
    obtain ⟨x,hx,rfl⟩ := mem_image.mp he
    obtain ⟨y,hy,he⟩ := mem_image.mp hf
    exact hn (b.same hne (mem_filter.mp hx).1 (mem_filter.mp hy).1 he.symm).1
  have he (c : C) : |((linksAt M R i u v c).card : ℝ) -
      (R i c u).card * (R i c v).card| ≤
      if c ∈ clashes M R i u v then (4:ℝ) else 0 := by
    have hh := card_image_of_injOn (s := (R i c u ×ˢ R i c v).filter fun z ↦ ¬ M.Adj z.1 z.2)
      (f := Sym2.mk) (fun _ hx _ hy he ↦
        (b.same hne (mem_filter.mp hx).1 (mem_filter.mp hy).1 he).2)
    rw [linksAt,hh]
    by_cases h : c ∈ clashes M R i u v
    · rw [if_pos h]
      have h₁ := card_filter_le (R i c u ×ˢ R i c v) (fun z ↦ ¬ M.Adj z.1 z.2)
      rw [card_product] at h₁
      have h₂ : (R i c u).card * (R i c v).card ≤ 4 :=
        Nat.mul_le_mul (b.bound _ _ _) (b.bound _ _ _)
      rw [← Nat.cast_mul,abs_le]
      have h₃ := Nat.cast_nonneg (α := ℝ)
        ((R i c u ×ˢ R i c v).filter fun z ↦ ¬ M.Adj z.1 z.2).card
      have h₄ : (((R i c u).card * (R i c v).card : ℕ) : ℝ) ≤ 4 := by exact_mod_cast h₂
      exact ⟨by linarith only [h₃,h₄],(sub_nonpos.mpr ((Nat.cast_le (α := ℝ)).mpr h₁)).trans
        (by norm_num)⟩
    · rw [if_neg h,filter_true_of_mem]
      · simp
      · intro z hz ha
        obtain ⟨hu,hv⟩ := mem_product.mp hz
        exact h (mem_filter.mpr ⟨mem_univ _,z.1,hu,z.2,hv,ha⟩)
  rw [b.edge_union hne,card_biUnion hd,Nat.cast_sum,joint,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (fun c _ ↦ he c)).trans ?_)
  rw [← sum_filter]
  simp [mul_comm]

end LinearArboricity.Cycles.StageRanks

/-!
At a fixed endpoint only few edges can have many colors in which the
two tokens are already ends of a common path.
-/

namespace LinearArboricity.Cycles.StageRanks

open Nibble Sampling LocalLemma Ranks

attribute [local instance 2500] pointDec rankDec

universe u

variable {V : Type u} [Fintype V] {I C Y : Type*} [Fintype C] [Fintype Y]
    {M : SimpleGraph V} {R : I → C → Y → Finset V} {i : I} {u v : Y}

noncomputable def matesAt (M : SimpleGraph V) (R : I → C → Y → Finset V)
    (i : I) (c : C) (x : V) :=
  univ.filter fun v ↦ ∃ y ∈ R i c v, M.Adj x y

omit [Fintype C] in
lemma Sites.one_mate (b : Sites M R) (i : I) (c : C) (x : V) :
    (matesAt M R i c x).card ≤ 1 := by
  refine card_le_one_iff.mpr ?_
  intro u v hu hv
  obtain ⟨_,y,hy,hxy⟩ := mem_filter.mp hu
  obtain ⟨_,z,hz,hxz⟩ := mem_filter.mp hv
  have hh : (M.neighborFinset x).card ≤ 1 := by rw [card_neighborFinset_eq_degree]; exact b.mate x
  have he := card_le_one_iff.mp hh ((mem_neighborFinset _ _ _).mpr hxy)
    ((mem_neighborFinset _ _ _).mpr hxz)
  subst z
  exact (b.unique _ _ _ _ _ _ _ hy hz).2.2

lemma Sites.clash_sum (b : Sites M R) (i : I) (u : Y) :
    ∑ v, (clashes M R i u v).card ≤ Fintype.card C * 2 := by
  have hh (c : C) : (univ.filter fun v ↦ c ∈ clashes M R i u v).card ≤ 2 := by
    have hs : (univ.filter fun v ↦ c ∈ clashes M R i u v) ⊆
        (R i c u).biUnion (matesAt M R i c) := by
      intro v hv
      obtain ⟨x,hx,y,hy,he⟩ := (mem_filter.mp (mem_filter.mp hv).2).2
      exact mem_biUnion.mpr ⟨x,hx,mem_filter.mpr ⟨mem_univ _,y,hy,he⟩⟩
    refine (card_le_card hs).trans (card_biUnion_le.trans ?_)
    exact (sum_le_sum (fun x _ ↦ b.one_mate i c x)).trans (by simpa using b.bound i c u)
  have he : ∑ v, (clashes M R i u v).card = ∑ c, (univ.filter fun v ↦ c ∈ clashes M R i u v).card := by
    simp only [card_eq_sum_ones,clashes,sum_filter,mem_filter,mem_univ,true_and]
    exact sum_comm
  rw [he]
  exact (sum_le_sum (fun c _ ↦ hh c)).trans (by simp)

variable {D : ℝ}

noncomputable def crowded (M : SimpleGraph V) (R : I → C → Y → Finset V) (D : ℝ)
    (i : I) (u : Y) :=
  univ.filter fun v ↦ (Fintype.card C : ℝ)/D < (clashes M R i u v).card

lemma Sites.crowded_bound (b : Sites M R) [Nonempty C] (hD : 0 < D) (i : I) (u : Y) :
    ((crowded M R D i u).card : ℝ) ≤ 2*D := by
  let S := crowded M R D i u
  have hh : ∑ _v ∈ S, (Fintype.card C : ℝ)/D ≤ ∑ v ∈ S, ((clashes M R i u v).card : ℝ) :=
    sum_le_sum fun _ hv ↦ (mem_filter.mp hv).2.le
  have hu : ∑ v ∈ S, ((clashes M R i u v).card : ℝ) ≤ Fintype.card C * 2 := by
    rw [← Nat.cast_sum]
    exact_mod_cast (sum_le_sum_of_subset (subset_univ S)).trans (b.clash_sum i u)
  rw [sum_const,nsmul_eq_mul,← mul_div_assoc,div_le_iff₀ hD] at hh
  have hp : (0:ℝ) < Fintype.card C := by positivity
  apply le_of_mul_le_mul_right _ hp
  exact (hh.trans (mul_le_mul_of_nonneg_right hu hD.le)).trans_eq (by ring)

end LinearArboricity.Cycles.StageRanks
