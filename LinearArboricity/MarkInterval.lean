import LinearArboricity.MarkChoice

/-! Intervals of unmarked visits. On an open walk the bound is 2s.
For a closed walk an interval through the starting point has two parts. -/

open Finset
open scoped Classical

namespace LinearArboricity.Marks

universe u v
variable {I : Type u} [Fintype I] {J : Type v} {s : ℕ}
    {n : I → ℕ} {hub : I × ℕ → J} {M : Finset (I × ℕ)}

theorem Marked.interval (h : Marked n hub s M) (hs : 0 < s) {i : I} {a b : ℕ}
    (hb : b ≤ n i) (hn : ∀ k, a ≤ k → k < b → (i,k) ∉ M) : b < a + 2 * s := by
  by_contra! hle
  let c := a / s + 1
  have hc : a ≤ c * s ∧ c * s ≤ a + s := by
    have h1 := Nat.div_mul_le_self a s
    have h2 := Nat.mod_add_div a s
    have h3 := Nat.mod_lt a hs
    rw [mul_comm s] at h2
    unfold c
    rw [Nat.succ_mul]
    omega
  have he : c < n i / s := by
    apply Nat.le_div_iff_mul_le hs |>.mpr
    rw [Nat.succ_mul]
    omega
  obtain ⟨k,hk,hmem⟩ := h.full i c he
  exact hn _ (by omega) (by omega) hmem

theorem Marked.cyclic (h : Marked n hub s M) (hs : 0 < s) {i : I} {a b : ℕ}
    (hb : b ≤ a) (ha : a ≤ n i)
    (hn : ∀ k, k < n i → (a ≤ k ∨ k < b) → (i,k) ∉ M) : n i - a + b < 3 * s := by
  have he := h.interval hs (i := i) (a := a) (b := n i) le_rfl
    (fun k hk he => hn k he (Or.inl hk))
  have hl : b < s := by
    by_contra! hle
    have hu : 0 < n i / s := Nat.div_pos (by omega) hs
    obtain ⟨k,hk,hmem⟩ := h.full i 0 hu
    rw [zero_mul,zero_add] at hmem
    exact hn k (by omega) (Or.inr (by omega)) hmem
  omega

end LinearArboricity.Marks
