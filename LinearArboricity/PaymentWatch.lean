import LinearArboricity.PaymentHistory
import LinearArboricity.HistoryStart

/-! Simultaneous protection of the waiting groups, kernel subgraphs,
exterior sets, and neighborhoods inside the bipartite expanders. -/

open Finset SimpleGraph Real
open scoped Classical

namespace LinearArboricity.Payment
open Body Scale Waiting

universe u

variable {V : Type u} [Fintype V] {I : Type*} [Fintype I] {d k r i t : ℕ} {w K D : ℝ}
    {M G J H : SimpleGraph V} {X Y S : Finset V} {U : Finset (Finset V)}
    {A : Type*} [Fintype A] {μ : A → V → ℝ} {N : A → ℝ}
    {P : Finset (SimpleGraph V)} {F B : I → SimpleGraph V} {c : I → ℕ}
    {L M₀ : SimpleGraph V} {Z : Finset V}
open Protect

noncomputable def watch (U : Finset (Finset V)) (P : Finset (SimpleGraph V))
    (F B : I → SimpleGraph V) :=
  Sum.elim (Protect.test U P) (Sum.elim (neighborhoods F) (neighborhoods B))

noncomputable def allowance (U : Finset (Finset V)) (P : Finset (SimpleGraph V))
    (B : I → SimpleGraph V) (d : ℕ) (c : I → ℕ) :=
  Sum.elim (Protect.ceiling U P d)
    (Sum.elim (Function.uncurry (fun i (_ : V) => 2 * (c i : ℝ)))
      (Function.uncurry (fun i => Protect.limit d (B i))))

theorem watch_all (hd : Pool.Large d)
    (hh : Measures (Protect.test U P) (Protect.ceiling U P d) 4 d)
    (hs : ∀ i, Stage.minimum d ≤ c i) (hg : ∀ i v, (F i).degree v ≤ 2*c i)
    (hb : ∀ i, B i ≤ F i) (hk : ∀ v, ∑ i, (F i).degree v ≤ d) :
    Measures (watch U P F B) (allowance U P B d c) 5 d := by
  have hn : 2 ≤ d := by
    have hh : (1:ℝ) < d := hd.regular.degree
    exact_mod_cast hh
  have h1 := protect_neighbors (F := F) (K := 1)
    (R := fun i _ => 2*(c i:ℝ)) (fun i v => by dsimp only; exact_mod_cast hg i v)
    (d := d) (fun i _ => by
      have hh := pow_le_pow_left₀ (zero_le_one.trans hd.growth.log_degree.le) hd.log 12
      linarith only [hh,min_cost hd (hs i),Nat.cast_nonneg (α := ℝ) (c i)])
    (fun v => by rw [pow_one]; exact hk v)
  have h2 := protect_neighbors (F := B) (K := 1)
    (R := fun i => Protect.limit d (B i)) (fun _ _ => le_max_right _ _)
    (d := d) (fun _ _ => le_max_left _ _) (fun v => by
      rw [pow_one]
      exact (sum_le_sum fun i _ => degree_le_of_le (hb i)).trans (hk v))
  exact hh.combine (h1.combine h2 hn) hn

namespace History

variable (h : History d w K (watch U P F B) (allowance U P B d c) X Y i t)
    (b : Limits d w K D i t)
include h b
omit [Fintype I]

theorem real_neighbors (j : I) (v : V)
    (hh : (degIn (F j) X v : ℝ) ≤ iota w * c j / (2 * sep w i)) :
    (degIn (F j) Y v : ℝ) ≤ iota w * c j / sep w i ∧
      (degIn (F j) Y v : ℝ) ≤ iota w * c j := by
  have hh' := h.measured b (Sum.inr (Sum.inl (j,v))) (by
    change 0 ≤ 2*(c j:ℝ)
    positivity)
  change ∑ u ∈ Y, neighborhoods F (j,v) u ≤ (∑ u ∈ X, neighborhoods F (j,v) u) +
    iota w / (4 * sep w i) * (2 * c j) at hh'
  rw [neighbor_sum, neighbor_sum] at hh'
  have hp := (b.scales.base i).positive_cost
  have hi := b.scales.iota_pos
  have hc : (degIn (F j) Y v : ℝ) ≤ iota w * c j / sep w i := by
    refine hh'.trans ((add_le_add_right hh _).trans_eq ?_)
    field_simp
    ring
  exact ⟨hc, hc.trans (div_le_self (by positivity) (b.scales.base i).cost)⟩

lemma kernel_neighbors (j : I) (v : V)
    (hl : (B j).degree v ≠ 0 → log d ^ 12 ≤ (B j).degree v)
    (hh : (degIn (B j) X v : ℝ) ≤ iota w / 2 * (B j).degree v) :
    (degIn (B j) Y v : ℝ) ≤ iota w * (B j).degree v := by
  by_cases hv : (B j).degree v = 0
  · have hn : degIn (B j) Y v ≤ (B j).degree v := card_le_card inter_subset_left
    rw [hv, Nat.cast_zero, mul_zero]
    exact_mod_cast hn.trans hv.le
  have he : Protect.limit d (B j) v = (B j).degree v := max_eq_right (hl hv)
  have hh' := h.total b (Sum.inr (Sum.inr (j,v))) (by
    change 0 ≤ Protect.limit d (B j) v
    rw [he]; positivity)
  change ∑ u ∈ Y \ X, neighborhoods B (j,v) u ≤ iota w / 4 * Protect.limit d (B j) v at hh'
  rw [neighbor_sum,he] at hh'
  have hu := degIn_union (B j) X (Y \ X) v
  rw [union_sdiff_of_subset h.old] at hu
  linarith only [hh', hh, hu, mul_nonneg b.scales.iota_pos.le
    (Nat.cast_nonneg (α := ℝ) ((B j).degree v))]

lemma light (hd : Pool.Large d) (hj : J ∈ P) (he : Expander J d) :
    Light J (Y \ X) (iota w / 4) := by
  intro v
  by_cases hv : v ∈ verts J
  · have hv' : Protect.limit d J v = J.degree v :=
      max_eq_right ((log_floor hd).trans (he.degree _ hv))
    have hh := h.total b (Sum.inl (Sum.inr (⟨J,hj⟩,v))) (by
      change 0 ≤ Protect.limit d J v
      rw [hv']; positivity)
    change ∑ u ∈ Y \ X, indicator (J.neighborFinset v) u ≤ iota w / 4 * Protect.limit d J v at hh
    rw [indicator_sum, hv'] at hh
    exact hh
  · have hn : degIn J (Y \ X) v ≤ J.degree v := card_le_card inter_subset_left
    rw [degree_out hv, Nat.cast_zero, mul_zero]
    exact_mod_cast hn.trans (degree_out hv).le

theorem tags {ks : List ℕ} {m : Fin ks.length → V → ℕ} {a : V → ℕ} {z : ℕ}
    (hd : Pool.Large d) (hj : J ∈ P) (he : Expander J d)
    (hs : Stage.Schedule (Stage.minimum d) z ks r) (ht : Tagged J d r ks m a)
    (hx : Light J X (iota w / 12)) :
    (∑ v ∈ Y, (a v:ℝ)) ≤ iota w * r * weight d J ∧
      ∀ l, ∑ v ∈ Y, (m l v:ℝ) ≤ iota w * ks.get l * weight d J := by
  have hl := hx.union (h.light b hd hj he)
  rw [union_sdiff_of_subset h.old] at hl
  have hr : Stage.minimum d ≤ r := by have := hs.remainder.1; omega
  have hh := ht.blocked hd he hr (cost_lower hs) hl
  rw [show 3 * (iota w / 12 + iota w / 4) = iota w by ring] at hh
  exact hh

end History
end LinearArboricity.Payment
