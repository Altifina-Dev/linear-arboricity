import LinearArboricity.DenseQuota
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.BigOperators

/-! The assignment of path ends in v44 §5, lines 1338–1341. A direct
two-position exchange proves the dense special case of Hall's theorem. -/

open scoped Classical
open Finset

namespace LinearArboricity.Dense

universe u

theorem dense_assignment {A B : Type*} [Fintype A] [Fintype B] (R : A → B → Prop)
    [∀ a b, Decidable (R a b)]
    (hcard : Fintype.card A = Fintype.card B)
    (hbad : ∀ a b, (∑ y, if R a y then 0 else 1) +
      (∑ x, if R x b then 0 else 1) < Fintype.card A) :
    ∃ e : A ≃ B, ∀ a, R a (e a) := by
  let good := fun e : A ≃ B => univ.filter fun a => R a (e a)
  have he : (univ : Finset (A ≃ B)).Nonempty := ⟨Fintype.equivOfCardEq hcard, mem_univ _⟩
  obtain ⟨e, _, hmax⟩ := exists_max_image univ (fun e => (good e).card) he
  refine ⟨e, fun a => ?_⟩
  by_contra ha
  obtain ⟨j, haj, hja⟩ : ∃ j, R a (e j) ∧ R j (e a) := by
    by_contra! h
    apply (hbad a (e a)).not_ge
    have hr : (∑ y : B, if R a y then 0 else 1 : ℕ) =
        ∑ x : A, if R a (e x) then 0 else 1 := (Equiv.sum_comp e _).symm
    rw [hr, ← sum_add_distrib]
    calc
      _ = ∑ _ : A, 1 := by simp
      _ ≤ _ := by
        refine sum_le_sum fun x _ => ?_
        by_cases hx : R a (e x)
        · simp [hx, h x hx]
        · simp [hx]
  let e' := (Equiv.swap a j).trans e
  have ha' : a ∈ good e' := by simp [good, e', haj]
  have hj' : j ∈ good e' := by simp [good, e', hja]
  have hlt : good e ⊂ good e' := by
    refine ⟨?_, fun h => ha (mem_filter.mp (h ha')).2⟩
    intro x hx
    by_cases hxa : x = a
    · exact hxa.symm ▸ ha'
    by_cases hxj : x = j
    · exact hxj.symm ▸ hj'
    simpa only [good, mem_filter, e', Equiv.trans_apply, Equiv.swap_apply_of_ne_of_ne hxa hxj]
      using hx
  exact (card_lt_card hlt).not_ge (hmax _ (mem_univ _))

variable {V : Type u} [Fintype V] {G : SimpleGraph V} {q d : ℕ} {η : ℝ}
  {F : Fin q → SimpleGraph V} {U : Finset V} {r : Fin q → ℕ}

lemma forbidden_vertices (hF : Partitions (outsideClusters G {U}) F) (i : Fin q) :
    (∑ v : U, if (F i).degree v = 0 then 0 else 1 : ℕ) ≤ cutSize (F i) U := by
  rw [← degree_sum_eq_cutSize (hF.2.1 i), ← sum_attach U]
  refine sum_le_sum fun _ _ => ?_
  split <;> omega

lemma forbidden_ends (hF : Partitions (outsideClusters G {U}) F)
    (hr : Quotas F U r) (v : V) :
    (∑ a : Σ i, Fin (r i), if (F a.1).degree v = 0 then 0 else 1 : ℕ) ≤
      4 * (outsideClusters G {U}).degree v := by
  rw [Fintype.sum_sigma, hF.degree_eq_sum, mul_sum]
  refine sum_le_sum fun i _ => ?_
  change (∑ _ : Fin (r i), if (F i).degree v = 0 then 0 else 1 : ℕ) ≤ 4 * (F i).degree v
  simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
  have := hr.small i
  split <;> simp only [mul_zero, mul_one] <;> omega

structure EndAssignment (F : Fin q → SimpleGraph V) (U : Finset V)
    (E : Fin q → Finset V) : Prop where
  subset : ∀ i, E i ⊆ U
  unique : ∀ x ∈ U, ∃! i, x ∈ E i
  nonempty : ∀ i, (E i).Nonempty
  small : ∀ i, (E i).card ≤ 4
  parity : ∀ i, (E i).card % 2 = cutSize (F i) U % 2
  free : ∀ i, ∀ x ∈ E i, (F i).degree x = 0

theorem assign_ends (hG : ClusterRequirements G U d η)
    (hF : Partitions (outsideClusters G {U}) F) (hc : CutRequirements F U d η)
    (hq : 2 * q = d + 1) (heta : η < 1 / 10) :
    ∃ E, EndAssignment F U E := by
  obtain ⟨r, hr⟩ := quotas_exist hG hF hc hq heta
  have hn : Fintype.card (Σ i, Fin (r i)) = U.card := by
    simp [Fintype.card_sigma, hr.total]
  have hroom : 5 * η * d < (U.card : ℝ) := by
    have hu : (q : ℝ) ≤ U.card := by exact_mod_cast size_ge hc hq
    have hq' : 2 * (q : ℝ) = d + 1 := by exact_mod_cast hq
    linarith [mul_le_mul_of_nonneg_right heta.le (Nat.cast_nonneg d)]
  let R := fun (a : Σ i, Fin (r i)) (x : U) => (F a.1).degree x = 0
  have hbad : ∀ a x, (∑ y, if R a y then 0 else 1) + (∑ b, if R b x then 0 else 1) <
      Fintype.card (Σ i, Fin (r i)) := by
    intro a x
    rw [hn]
    refine lt_of_le_of_lt (Nat.add_le_add (forbidden_vertices hF a.1)
      (forbidden_ends hF hr x)) ?_
    have hsum : (degIn G U x : ℝ) + (outsideClusters G {U}).degree x = d := by
      rw [degree_outside G x.property]
      exact_mod_cast (degIn_add_out G U x).trans (hG.2 x x.property).1
    have hlt : (cutSize (F a.1) U : ℝ) + 4 * (outsideClusters G {U}).degree x < U.card := by
      linarith [hc.1 a.1, (hG.2 x x.property).2]
    exact_mod_cast hlt
  obtain ⟨e, he⟩ := dense_assignment R (hn.trans (Fintype.card_coe U).symm) hbad
  let E := fun i => univ.image fun j : Fin (r i) => (e ⟨i, j⟩).val
  have hcard (i) : (E i).card = r i := by
    have hinj : Function.Injective (fun j : Fin (r i) => (e ⟨i, j⟩).val) := by
      intro j k hjk
      exact Sigma.mk.inj_iff.mp (e.injective (Subtype.ext hjk)) |>.2 |> eq_of_heq
    simp [E, card_image_of_injective _ hinj]
  refine ⟨E, ?_, ?_, fun i => card_pos.mp ((hcard i).symm ▸ hr.positive i),
    fun i => (hcard i).le.trans (hr.small i), fun i => by rw [hcard, hr.parity], ?_⟩
  · intro i x hx
    obtain ⟨j, _, rfl⟩ := mem_image.mp hx
    exact (e ⟨i, j⟩).property
  · intro x hx
    obtain ⟨⟨i, j⟩, hij⟩ := e.surjective ⟨x, hx⟩
    refine ⟨i, mem_image.mpr ⟨j, mem_univ _, congrArg Subtype.val hij⟩, ?_⟩
    intro k hk
    obtain ⟨l, _, hkl⟩ := mem_image.mp hk
    have hm : e ⟨k, l⟩ = ⟨x, hx⟩ := Subtype.ext hkl
    exact congrArg Sigma.fst (e.injective (hm.trans hij.symm))
  · intro i x hx
    obtain ⟨j, _, rfl⟩ := mem_image.mp hx
    exact he ⟨i, j⟩

end LinearArboricity.Dense
