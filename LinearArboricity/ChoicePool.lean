import LinearArboricity.ChoiceDraw

/-!
# Reserving the spare edges of §6.1

Two rounds of path sampling give a positive spare fraction depending only
on α. This avoids applying a bounded differences estimate to pairs of bits.
-/

open scoped Classical
open Finset SimpleGraph Real

namespace LinearArboricity.Cycles

universe u

variable {V : Type u} [Fintype V] {n b : ℕ} {α τ : ℝ} {M : SimpleGraph V}
    {L : Fin n → SimpleGraph V}

private theorem spare_count (G : SimpleGraph V) (X Y : Finset V) :
    ∑ y ∈ Y, degIn G X y ≤ 2 * (keep G (fun z ↦ z ∈ X ∪ Y)).edgeFinset.card := by
  let T := keep G (fun z ↦ z ∈ X ∪ Y)
  have he (y) (hy : y ∈ Y) : degIn G X y ≤ T.degree y := by
    refine card_le_card ?_
    intro x hx
    obtain ⟨h, hx⟩ := mem_inter.mp hx
    exact (T.mem_neighborFinset _ _).mpr ⟨(G.mem_neighborFinset _ _).mp h,
        mem_union_right _ hy, mem_union_left _ hx⟩
  exact (sum_le_sum he).trans ((sum_le_sum_of_subset (subset_univ Y)).trans
    T.sum_degrees_eq_twice_card_edges.le)

private theorem primary_count (G : SimpleGraph V) (X Y : Finset V) :
    G.edgeFinset.card ≤ (keep G (fun z ↦ z ∉ X ∪ Y)).edgeFinset.card +
      (∑ x ∈ X, G.degree x) + ∑ y ∈ Y, G.degree y := by
  have hd := keep_count G (fun z ↦ decide (z ∈ X ∪ Y))
  rw [← sum_filter] at hd
  simp only [decide_eq_true_eq, filter_mem_eq_inter, univ_inter] at hd
  have ho : (fun z ↦ decide (z ∈ X ∪ Y) = false) = (fun z ↦ z ∉ X ∪ Y) := by
    funext z
    simp
  rw [ho] at hd
  have he : (∑ z ∈ X ∪ Y, G.degree z) + (∑ z ∈ X ∩ Y, G.degree z) =
      (∑ z ∈ X, G.degree z) + ∑ z ∈ Y, G.degree z := sum_union_inter
  omega

theorem Lists.reserve_two (l : Lists M L b α) (ha : 0 < α) (ha' : α < 1)
    (ht : τ = α / 20) (hd : 32 ≤ b)
    (htail : 8 * log b ≤ τ^2 * (τ / 100 * (log b)^200) / 1000000) :
    ∃ A T U, ListReserve M L A T U α ((τ / 200)^2) := by
  have hp : 0 < τ := by linarith
  have hp' : τ < 1 / 10 := by linarith
  have hcount (j) : ((∑ x, (L j).degree x : ℕ) : ℝ) = 2 * (L j).edgeFinset.card := by
    exact_mod_cast (L j).sum_degrees_eq_twice_card_edges
  have hl (j) : τ / 100 * (log b)^200 ≤ ((∑ x, (L j).degree x : ℕ) : ℝ) := by
    rw [hcount]
    exact mul_le_mul (by linarith) (l.lower j) (by positivity) (by norm_num)
  have htail' (z : ℝ) (hz : τ / 100 * (log b)^200 ≤ z) :
      8 * log b ≤ τ^2 * z / 1000000 :=
    htail.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hz (sq_nonneg _)) (by norm_num))
  obtain ⟨X, cx, ux, lx⟩ := l.sample hp hp' hd univ (fun j ↦ htail' _ (hl j))
  have hlX (j) : τ / 100 * (L j).edgeFinset.card ≤ ((∑ x ∈ X, (L j).degree x : ℕ) : ℝ) := by
    have h := lx j
    simp only [hcount, degIn_full] at h
    linarith only [h]
  obtain ⟨Y, cy, uy, ly⟩ := l.sample hp hp' hd X (fun j ↦ htail' _
    ((mul_le_mul_of_nonneg_left (l.lower j) (by positivity)).trans (hlX j)))
  refine ⟨fun j ↦ keep (L j) (fun z ↦ z ∉ X ∪ Y), fun j ↦ keep (L j) (fun z ↦ z ∈ X ∪ Y),
    X ∪ Y, ?_, fun _ ↦ keep_le _ _, fun _ ↦ keep_le _ _, fun _ _ _ e ↦ e.2.1,
    fun _ _ _ e ↦ e.2.1, ?_, ?_⟩
  · intro x hx y hxy
    exact mem_union.mpr ((mem_union.mp hx).imp (fun h ↦ cx x h y hxy) (fun h ↦ cy x h y hxy))
  · intro j
    have he : ((L j).edgeFinset.card : ℝ) ≤
        (keep (L j) (fun z ↦ z ∉ X ∪ Y)).edgeFinset.card +
        ((∑ x ∈ X, (L j).degree x : ℕ) : ℝ) + ((∑ y ∈ Y, (L j).degree y : ℕ) : ℝ) := by
      exact_mod_cast primary_count (L j) X Y
    have ho := mul_le_mul_of_nonneg_right (show 2 * (τ / 10) ≤ α / 3 by linarith)
      (Nat.cast_nonneg (α := ℝ) (L j).edgeFinset.card)
    linarith only [he, ux j, uy j, ho]
  · intro j
    have he : ((∑ y ∈ Y, degIn (L j) X y : ℕ) : ℝ) ≤
        2 * (keep (L j) (fun z ↦ z ∈ X ∪ Y)).edgeFinset.card := by
      exact_mod_cast spare_count (L j) X Y
    have ho := (mul_le_mul_of_nonneg_left (hlX j) (by positivity : 0 ≤ τ / 200)).trans (ly j)
    linarith only [he, ho]

end LinearArboricity.Cycles
