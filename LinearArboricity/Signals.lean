import LinearArboricity.WaitingLinear
import LinearArboricity.TotalLoad

/-! Charges at all copies of the same hub are bounded together, even
when these copies occur in different groups. -/

open Finset
open scoped Classical

namespace LinearArboricity.Fragments
open Signs

universe u v w

variable {E : Type u} {V : Type v} {J : Type w}
    {L : List (List (Signed E))} {S : Finset E} {C : Finset (Signed E)}
    {g : Ends E V} {c : Ends E Bool}
    {m : ℕ} {hub : V → Option J}

theorem charges_sum (h : Cuts (fun a : Signed E => hub (tail g a.1)) m L.flatten C)
    (hp : Pieces g c S L) (j : J) (T : Finset E)
    (ht : ∀ e ∈ S, ∀ b, hub (g e b) = some j → e ∈ T)
    (U : Finset V) (hu : ∀ v ∈ U, hub v = some j) (x : Signed E → Bool) :
    ∑ v ∈ U, charges g v (cuts C x) L.flatten ≤ (⌈(T.card : ℝ) / m⌉₊ : ℤ) := by
  let R (v : V) := C.filter fun a => tail g a.1 = v
  have hd : (U : Set V).PairwiseDisjoint R := by
    intro v _ w _ he
    exact disjoint_left.mpr fun a ha hb =>
      he ((mem_filter.mp ha).2.symm.trans (mem_filter.mp hb).2)
  have he : U.biUnion R ⊆ C.filter fun a => hub (tail g a.1) = some j := by
    intro a ha
    obtain ⟨v,hv,ha⟩ := mem_biUnion.mp ha
    obtain ⟨ha,hv'⟩ := mem_filter.mp ha
    exact mem_filter.mpr ⟨ha,hv' ▸ hu v hv⟩
  have hi := (card_le_card he).trans (cut_count h hp j T ht)
  rw [card_biUnion hd] at hi
  refine le_trans (sum_le_sum (fun v _ => charges_at C x g v
    (List.Nodup.of_map _ hp.nodup))) ?_
  rw [← Nat.cast_sum]
  exact_mod_cast hi

theorem charges_nonneg (C : Finset (Signed E)) (x : Signed E → Bool) (g : Ends E V)
    (v : V) (p : List (Signed E)) : 0 ≤ charges g v (cuts C x) p := by
  rw [charges_eq]
  positivity

end LinearArboricity.Fragments

/-! A group of tags with known signs determines the rows and columns
of the linear tests. Opposite occurrences of one sign may cancel. -/

open Finset
open scoped Classical

namespace LinearArboricity.Fragments
open TagTest

universe u v w

variable {E : Type u} {J : Type v} {V : Type w} [Fintype V] [Fintype J]

noncomputable def fiber (T : V → Finset E) (name : E → J) (v : V) (j : J) :=
  (T v).filter fun e => name e = j

noncomputable def mult (T : V → Finset E) (name : E → J) (v : V) (j : J) :=
  (fiber T name v j).card

noncomputable def coeff (T : V → Finset E) (name : E → J) (bit : E → Bool) (v : V) (j : J) :=
  ∑ e ∈ fiber T name v j, sign (bit e)

variable {T : V → Finset E} {name : E → J} {bit : E → Bool} {k b : ℝ}

omit [Fintype V] in
theorem counts (v : V) (name : E → J) (T : V → Finset E) :
    ∑ j, mult T name v j = (T v).card := by
  simpa [mult,fiber] using (card_eq_sum_card_fiberwise
    (f := name) (s := T v) (t := univ) (fun _ _ => mem_univ _)).symm

theorem data (name : E → J) (bit : E → Bool) (hk : 0 < k) (hb : 0 < b)
    (ht : ∀ v, ((T v).card : ℝ) ≤ 2*k)
    (hd : ∀ u v e, e ∈ T u → e ∈ T v → u = v)
    (hs : ∀ j, (((univ.biUnion T).filter fun e => name e = j).card : ℝ) ≤ b) :
    Data (mult T name) (coeff T name bit) k b := by
  refine ⟨hk,hb,?_,?_,?_⟩
  · intro v j
    unfold coeff mult
    refine (abs_sum_le_sum_abs _ _).trans ?_
    have he (e : E) : |sign (bit e)| = 1 := by cases h : bit e <;> norm_num [sign,h]
    simp [he]
  · intro v
    rw [← Nat.cast_sum, counts]
    exact ht v
  · intro j
    let B := fun v => fiber T name v j
    have hu : (↑(univ : Finset V) : Set V).PairwiseDisjoint B := by
      intro v _ w _ hv
      apply disjoint_left.mpr
      exact fun e he he' => hv (hd v w e (mem_filter.mp he).1 (mem_filter.mp he').1)
    have hh : univ.biUnion B ⊆ (univ.biUnion T).filter (fun e => name e = j) := by
      intro e he
      obtain ⟨v,hv,he⟩ := mem_biUnion.mp he
      obtain ⟨he,hj⟩ := mem_filter.mp he
      exact mem_filter.mpr ⟨mem_biUnion.mpr ⟨v,hv,he⟩,hj⟩
    have hh' := card_le_card hh
    rw [card_biUnion hu] at hh'
    rw [← Nat.cast_sum]
    exact (Nat.cast_le.mpr hh').trans (hs j)

omit [Fintype V] in
theorem delta_formula (T : V → Finset E) (name : E → J) (bit : E → Bool) (x : J → Bool)
    (v : V) :
    delta (coeff T name bit) x v =
      ∑ e ∈ T v, sign (x (name e) == bit e) := by
  have he (j : J) : coeff T name bit v j * sign (x j) =
      ∑ e ∈ fiber T name v j, sign (x (name e) == bit e) := by
    rw [coeff,sum_mul]
    apply sum_congr rfl
    intro e ha
    rw [(mem_filter.mp ha).2]
    cases h : bit e <;> cases h' : x j <;> norm_num [sign]
  unfold delta
  simp_rw [he]
  exact sum_fiberwise_of_maps_to (g := name) (s := T v) (t := univ) (fun e (_ : e ∈ T v) => mem_univ (name e)) (fun e => sign (x (name e) == bit e))

omit [Fintype V] in
theorem inc_formula (T : V → Finset E) (name : E → J) (bit : E → Bool) (x : J → Bool)
    (v : V) (hk : 0 < k) :
    inc (coeff T name bit) k x v =
      (((T v).filter (fun e => x (name e) = bit e)).card : ℝ) / k - (T v).card / (2*k) := by
  have he (e : E) : sign (x (name e) == bit e) =
      2 * (if x (name e) = bit e then (1 : ℝ) else 0) - 1 := by
    cases h : x (name e) <;> cases h' : bit e <;> norm_num [sign]
  rw [inc,delta_formula]
  simp_rw [he]
  rw [sum_sub_distrib,← mul_sum,← sum_filter,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,
    mul_one,mul_one]
  field_simp

end LinearArboricity.Fragments
