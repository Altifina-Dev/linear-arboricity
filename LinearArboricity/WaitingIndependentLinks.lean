import LinearArboricity.WaitingDistinct

/-! A union bound over subsets with independent prescribed links. -/

open Finset
open scoped Classical

namespace LinearArboricity.Terminal
open LocalLemma Sampling

variable {V A I Ω : Type*} [Fintype V] [Fintype A] [Fintype Ω] {p : V → A → ℝ}
    {δ : ℝ} {S : Finset V} {s h : ℕ}

lemma union_events {q : Ω → ℝ} (hq : ∀ a, 0 ≤ q a)
    (F : Finset I) (P : I → Ω → Prop) (E : Ω → Prop)
    (he : ∀ a, E a → ∃ i ∈ F, P i a) :
    mean q (event E) ≤ ∑ i ∈ F, mean q (event (P i)) := by
  rw [← Cut.mean_sum]
  refine mean_le hq fun a => ?_
  have hn := fun i (_ : i ∈ F) => event_nn (P i) a
  by_cases ha : E a
  · obtain ⟨i,hi,h⟩ := he a ha
    exact (show event E a ≤ event (P i) a by simp [event,ha,h]).trans
      (single_le_sum hn hi)
  · rw [event,if_neg ha]
    exact sum_nonneg hn

lemma union_bound (hp : ∀ v a, 0 ≤ p v a) (ht : ∀ v, ∑ a, p v a = 1)
    (hd : 0 ≤ δ) (hd' : δ ≤ 1) (hs : S.card ≤ h) (pair : V → A → Prop)
    (hpair : ∀ v ∈ S, mean (p v) (event (pair v)) ≤ δ)
    (bad : (V → A) → Prop)
    (he : ∀ x, bad x → s ≤ (S.filter fun v => pair v (x v)).card) :
    mean (weight p) (event bad) ≤ 2^h * δ^s := by
  let F := S.powerset.filter fun T => s ≤ T.card
  let P := fun (T : Finset V) (x : V → A) => ∀ v ∈ T, pair v (x v)
  have he' (x) (hx : bad x) : ∃ T ∈ F, P T x :=
    ⟨S.filter fun v => pair v (x v),
      mem_filter.mpr ⟨mem_powerset.mpr (filter_subset _ _),he x hx⟩,
      fun _ hv => (mem_filter.mp hv).2⟩
  have hb (T) (hT : T ∈ F) : mean (weight p) (event (P T)) ≤ δ^s := by
    obtain ⟨hh,h'⟩ := mem_filter.mp hT
    exact independent_pairs hp ht hd hd' h' pair
      (fun v hv => hpair v (mem_powerset.mp hh hv))
  refine (union_events (fun _ => prod_nonneg (fun _ _ => hp _ _)) F P bad he').trans
    ((sum_le_sum hb).trans ?_)
  rw [sum_const,nsmul_eq_mul]
  have hF : F.card ≤ 2^h := by
    refine (card_filter_le _ _).trans ?_
    rw [card_powerset]
    exact Nat.pow_le_pow_right (by decide) hs
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hF) (pow_nonneg hd _)

end LinearArboricity.Terminal
