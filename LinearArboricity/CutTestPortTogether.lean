import LinearArboricity.CutTransferStage
import LinearArboricity.ChoiceUniform

/-!
The initial coincidence test (T3). Each color involves at most four
independent bits, for at most two tokens at each end of the edge.
-/

open Finset Real SimpleGraph
open scoped Classical

namespace LinearArboricity.Cut.Draw

open Sampling LocalLemma

variable {C X : Type*} [Fintype C] [Fintype X] {R S : C → Finset X} {p k : ℝ}

def Hit (R : Finset X) (x : X → Bool) := ∃ i ∈ R, x i = true

noncomputable def hits (R S : C → Finset X) (x : X → Bool) :=
  univ.filter fun j ↦ Hit (R j) x ∧ Hit (S j) x

noncomputable def reads (R S : C → Finset X) := univ.biUnion fun j ↦ R j ∪ S j

structure Neighbors (R S : C → Finset X) : Prop where
  left : Cells R
  right : Cells S
  disjoint : ∀ j, Disjoint (R j) (S j)
  separate : ∀ j l x, x ∈ R j ∪ S j → x ∈ R l ∪ S l → j = l

omit [Fintype X] in
lemma card_hits (R S : C → Finset X) (x : X → Bool) :
    ((hits R S x).card : ℝ) ≤ ∑ j, mark R x j * mark S x j := by
  calc
    _ = ∑ _j ∈ hits R S x, (1:ℝ) := by simp
    _ ≤ ∑ j ∈ hits R S x, mark R x j * mark S x j := by
      refine sum_le_sum fun j hj ↦ ?_
      obtain ⟨_,⟨a,ha,ha'⟩,⟨b,hb,hb'⟩⟩ := mem_filter.mp hj
      exact one_le_mul_of_one_le_of_one_le
        (Nat.one_le_cast.mpr (card_pos.mpr ⟨a,mem_filter.mpr ⟨ha,ha'⟩⟩))
        (Nat.one_le_cast.mpr (card_pos.mpr ⟨b,mem_filter.mpr ⟨hb,hb'⟩⟩))
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ ↦ by
      unfold mark
      positivity

omit [Fintype C] in
lemma mark_product (a : Neighbors R S) (p : ℝ) (j : C) :
    mean (weight (fun _ : X ↦ coin p)) (fun x ↦ mark R x j * mark S x j) =
      (R j).card * ((S j).card * p^2) := by
  simp only [mark_sum,sum_mul]
  simp only [mul_sum]
  rw [mean_sum]
  have he (u) (hu : u ∈ R j) :
      mean (weight (fun _ : X ↦ coin p)) (fun x ↦ ∑ v ∈ S j,
        (if x u then (1:ℝ) else 0) * (if x v then 1 else 0)) = (S j).card * p^2 := by
    rw [mean_sum,← nsmul_eq_mul,← sum_const]
    refine sum_congr rfl fun v hv ↦ ?_
    have hn : u ≠ v := fun h ↦ disjoint_left.mp (a.disjoint j) hu (h ▸ hv)
    rw [Cycles.Ranks.mean_pair (p := fun _ : X ↦ coin p) (fun _ ↦ coin_sum _) hn
      (fun r s ↦ (if r then 1 else 0) * (if s then 1 else 0))]
    simp [mean,coin,sq]
  rw [← nsmul_eq_mul,← sum_const]
  exact sum_congr rfl he

lemma Neighbors.expectation (a : Neighbors R S) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hk : (Fintype.card C : ℝ) ≤ k) :
    mean (weight (fun _ : X ↦ coin p)) (fun x ↦ ((hits R S x).card : ℝ)) ≤ 4*p^2*k := by
  refine le_trans (mean_le (fun _ ↦ prod_nonneg fun _ _ ↦ coin_pos hp hp' _)
    (card_hits R S)) ?_
  rw [mean_sum]
  have he (j : C) : (R j).card * ((S j).card * p^2) ≤ 2*(2*p^2) :=
    mul_le_mul (by exact_mod_cast a.left.rows j) (mul_le_mul_of_nonneg_right
      (by exact_mod_cast a.right.rows j) (sq_nonneg _)) (by positivity) (by norm_num)
  refine le_trans (sum_le_sum (fun j _ ↦ (mark_product a p j).le.trans (he j))) ?_
  rw [sum_const,nsmul_eq_mul,card_univ]
  linarith only [mul_le_mul_of_nonneg_right hk (sq_nonneg p)]

omit [Fintype X] in
lemma hit_iff {T : Finset X} {x y : X → Bool} (h : ∀ i ∈ T, x i = y i) :
    Hit T x ↔ Hit T y := by
  unfold Hit
  exact exists_congr fun i ↦ and_congr_right fun hi ↦ by rw [h i hi]

omit [Fintype X] in
lemma read_hits (R S : C → Finset X) : Reads (fun x ↦ ((hits R S x).card : ℝ)) (reads R S) := by
  intro x y h
  have he : hits R S x = hits R S y := by
    ext j
    simp only [hits,mem_filter]
    rw [hit_iff (T := R j) (fun i hi ↦ h i (mem_biUnion.mpr ⟨j,mem_univ _,mem_union_left _ hi⟩)),
      hit_iff (T := S j) (fun i hi ↦ h i (mem_biUnion.mpr ⟨j,mem_univ _,mem_union_right _ hi⟩))]
  dsimp only
  rw [he]

omit [Fintype X] in
lemma Neighbors.changes (a : Neighbors R S) :
    Changes (fun x ↦ ((hits R S x).card : ℝ)) (reads R S) (fun _ ↦ 1) := by
  intro u hu x y he
  obtain ⟨j,_,hj⟩ := mem_biUnion.mp hu
  have hh : (hits R S x).erase j = (hits R S y).erase j := by
    ext i
    by_cases h : i = j
    · simp [h]
    have hx v (hv : v ∈ R i ∪ S i) : x v = y v :=
      he v (fun hv' ↦ h (a.separate i j v hv (hv'.symm ▸ hj)))
    simp only [mem_erase,hits,mem_filter]
    rw [hit_iff (T := R i) (fun v hv ↦ hx v (mem_union_left _ hv)),
        hit_iff (T := S i) (fun v hv ↦ hx v (mem_union_right _ hv))]
  have hl := congrArg Finset.card hh
  have hi (z : X → Bool) := card_erase_eq_ite (s := hits R S z) (a := j)
  have h₁ : (hits R S x).card ≤ (hits R S y).card + 1 := by
    rw [hi,hi] at hl
    split_ifs at hl <;> omega
  have h₂ : (hits R S y).card ≤ (hits R S x).card + 1 := by
    rw [hi,hi] at hl
    split_ifs at hl <;> omega
  rw [abs_le]
  have h₁' := (Nat.cast_le (α := ℝ)).mpr h₁
  have h₂' := (Nat.cast_le (α := ℝ)).mpr h₂
  push_cast at h₁' h₂'
  constructor <;> linarith only [h₁',h₂']

omit [Fintype X] in
lemma Neighbors.card (a : Neighbors R S) : (reads R S).card ≤ Fintype.card C * 4 := by
  refine card_biUnion_le.trans ?_
  have hh (i : C) : (R i ∪ S i).card ≤ 4 :=
    (card_union_le _ _).trans (Nat.add_le_add (a.left.rows i) (a.right.rows i))
  exact (sum_le_sum (fun i _ ↦ hh i)).trans (by simp)

theorem Neighbors.together (a : Neighbors R S) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hk : (Fintype.card C : ℝ) ≤ k) :
    mean (weight (fun _ : X ↦ coin p))
      (fun x ↦ if 10*p^2*k < (hits R S x).card then 1 else 0) ≤ 2 * exp (-(p^4*k)) := by
  have hc : ((reads R S).card : ℝ) ≤ k*4 := by
    refine le_trans (Nat.cast_le.mpr a.card) ?_
    push_cast
    exact mul_le_mul_of_nonneg_right hk (by norm_num)
  have he : p^4*k + (2*p^2)^2/8*(∑ _j ∈ reads R S, (1:ℝ)^2) ≤ (2*p^2)*(6*p^2*k) := by
    rw [sum_const,nsmul_eq_mul,one_pow,mul_one]
    have hn := (Nat.cast_nonneg (α := ℝ) _).trans hk
    linarith only [mul_le_mul_of_nonneg_left hc (show 0 ≤ p^4 by positivity),
      mul_nonneg (show 0 ≤ p^4 by positivity) hn]
  refine hoeffding_tail (fun _ ↦ coin_pos hp hp') (fun _ ↦ coin_sum _) (read_hits R S)
    a.changes (by positivity) he _ ?_
  intro x hx
  exact le_trans (by linarith only [hx,a.expectation hp hp' hk]) (le_abs_self _)

end LinearArboricity.Cut.Draw

/-!
Add the unmatched tokens to the randomly selected ones. The increment
in the set of coincident colors is bounded by the extra ports at the
two endpoints.
-/

namespace LinearArboricity.Cut.Draw

open Join Body Scale

variable {V X C I : Type*} [Fintype C] {U : C → Type*} [∀ j, Fintype (U j)]
    {c : ∀ j, U j → I} {loc : ∀ j, U j → V} {Q : I → SimpleGraph V}
    {R : I → C → V → Finset X} {f : X → Bool} {d : ℕ} {k : ℝ}

def Occupied (c : ∀ j, U j → I) (loc : ∀ j, U j → V) (i : I) (j : C) (v : V) :=
  ∃ x : Group c i j, loc j x = v

noncomputable def added (c : ∀ j, U j → I) (loc : ∀ j, U j → V)
    (R : I → C → V → Finset X) (f : X → Bool) (i : I) (v : V) :=
  univ.filter fun j ↦ Occupied c loc i j v ∧ ¬Hit (R i j v) f

def FewAdded (c : ∀ j, U j → I) (loc : ∀ j, U j → V)
    (R : I → C → V → Finset X) (f : X → Bool) (d : ℕ) (k : ℝ) :=
  ∀ i v, ((added c loc R f i v).card : ℝ) ≤ tau d^2 * k / 2

def Together (R : I → C → V → Finset X) (f : X → Bool) (Q : I → SimpleGraph V) (d : ℕ) (k : ℝ) :=
  ∀ i u v, (Q i).Adj u v →
    ((hits (fun j ↦ R i j u) (fun j ↦ R i j v) f).card : ℝ) ≤ 10*tau d^2*k

set_option maxHeartbeats 800000 in
theorem Together.coincidences (h : Together R f Q d k) (a : FewAdded c loc R f d k) :
    Coincidences c loc Q d k := by
  intro i u v he
  let T := hits (fun j ↦ R i j u) (fun j ↦ R i j v) f
  let S := univ.filter fun j ↦
    (∃ x : Group c i j, loc j x = u) ∧ (∃ y : Group c i j, loc j y = v)
  have hs : S ⊆ T ∪ added c loc R f i u ∪ added c loc R f i v := by
    intro j hj
    obtain ⟨_,h₁,h₂⟩ := mem_filter.mp hj
    by_cases hu : Hit (R i j u) f
    · by_cases hv : Hit (R i j v) f
      · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨mem_univ _,hu,hv⟩))
      · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,h₂,hv⟩)
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨mem_univ _,h₁,hu⟩))
  have hh : S.card ≤ T.card + (added c loc R f i u).card + (added c loc R f i v).card :=
    (card_le_card hs).trans ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _))
  have hc := (Nat.cast_le (α := ℝ)).mpr hh
  push_cast at hc
  change (S.card : ℝ) ≤ _
  refine hc.trans ?_
  unfold T
  linarith only [h i u v he,a i u,a i v]

end LinearArboricity.Cut.Draw
