import LinearArboricity.WaitingPassage

/-! No forbidden return: apply the local lemma with a bound on the total
mass of passages through any one internal vertex. -/

open Finset Real
open scoped Classical

namespace LinearArboricity.Terminal
open LocalLemma Sampling

variable {V A I : Type*} [Fintype V] [Fintype A] [Fintype I] {p : V → A → ℝ}
    {δ n d : ℝ} {S : I → Finset V} {s : ℕ} {pass : I → (V → A) → Prop}

structure Returns (p : V → A → ℝ) (pass : I → (V → A) → Prop) (S : I → Finset V)
    (s : ℕ) (δ n d : ℝ) : Prop where
  read : ∀ i x y, (∀ v ∈ S i, x v = y v) → (pass i x ↔ pass i y)
  nonempty : ∀ i, (S i).Nonempty
  size : ∀ i, ((S i).card : ℝ) ≤ d
  reveal : ∀ v, ∃ (hidden : I → Finset V) (pairs : I → V → A → Prop)
    (seen : I → (V → A) → Prop),
      (∀ i, v ∈ S i → s ≤ (hidden i).card) ∧
      (∀ i, v ∈ S i → ∀ u ∈ hidden i, mean (p u) (event (pairs i u)) ≤ δ) ∧
      (∀ i, v ∈ S i → ∀ x y, pass i (mix (hidden i) x y) →
        seen i x ∧ ∀ u ∈ hidden i, pairs i u (y u)) ∧
      (∀ x, ((univ.filter fun i => v ∈ S i ∧ seen i x).card : ℝ) ≤ n)

lemma Returns.charge (h : Returns p pass S s δ n d) (hp : ∀ v a, 0 ≤ p v a)
    (ht : ∀ v, ∑ a, p v a = 1) (hd : 0 ≤ δ) (hd' : δ ≤ 1) (v : V) :
    ∑ i with v ∈ S i, mean (weight p) (event (pass i)) ≤ n*δ^s := by
  obtain ⟨H, P, B, hs, hP, he, hB⟩ := h.reveal v
  let T := univ.filter (fun i => v ∈ S i)
  have hh (i) (hi : i ∈ T) :
      mean (weight p) (event (pass i)) ≤ mean (weight p) (event (B i)) * δ^s := by
    have hu := (mem_filter.mp hi).2
    exact Terminal.reveal hp ht hd hd' (hs i hu) _ (hP i hu) _ _ (he i hu)
  refine (sum_le_sum hh).trans ?_
  rw [← sum_mul]
  refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hd _)
  have he' (x : V → A) : ∑ i ∈ T, event (B i) x ≤ n := by
    unfold event T
    rw [← sum_filter, filter_filter, sum_const, nsmul_eq_mul, mul_one]
    exact hB x
  have hn x : 0 ≤ weight p x := prod_nonneg fun u _ => hp u _
  have hu := mean_le hn he'
  rw [Cut.mean_sum, mean_const (weight_sum ht)] at hu
  exact hu

theorem Returns.avoid (h : Returns p pass S s δ n d) (hp : ∀ v a, 0 ≤ p v a)
    (ht : ∀ v, ∑ a, p v a = 1) (hd : 0 ≤ δ) (hd' : δ ≤ 1)
    (hn : 0 ≤ n) (hu : δ^s + d*(n*δ^s) ≤ 1/4) :
    ∃ x, 0 < weight p x ∧ ∀ i, ¬ pass i x := by
  have hb (i) : mean (weight p) (event (pass i)) ≤ δ^s := by
    obtain ⟨v,hv⟩ := h.nonempty i
    ·
      obtain ⟨H, P, B, hs, hP, he, hB⟩ := h.reveal v
      refine (Terminal.reveal hp ht hd hd' (hs i hv) _ (hP i hv) _ _ (he i hv)).trans ?_
      refine mul_le_of_le_one_left (pow_nonneg hd _) ?_
      rw [← mean_const (weight_sum ht) 1]
      refine mean_le (fun _ => prod_nonneg (fun _ _ => hp _ _)) ?_
      intro x
      unfold event
      split <;> norm_num
  obtain ⟨x,hx,he⟩ := simultaneous hp ht id S (fun i => event (pass i))
    (fun i x => event_nn _ _) (fun i x y hh => by simp only [event,h.read i x y hh])
    (a := δ^s) (fun i => by simpa [sum_filter] using hb i)
    (h.charge hp ht hd hd')
    (fun i => le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right (h.size i)
      (mul_nonneg hn (pow_nonneg hd _)))) hu)
  refine ⟨x,hx,fun i hi => ?_⟩
  have hh := he i
  simp [event,hi] at hh

end LinearArboricity.Terminal
