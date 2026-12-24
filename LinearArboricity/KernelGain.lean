import LinearArboricity.Steady
import LinearArboricity.PaymentBranch

/-! Blocked neighbors through a split of a stage, including the
neighbors blocked in this very round. -/

open Finset SimpleGraph
open scoped Classical

namespace LinearArboricity.Channel
open Potential Splitting

universe u v
variable {V : Type u} [Fintype V] {C : Type v} [Fintype C]
    {G H : SimpleGraph V} {U X : Finset V} {o : V → V → Bool}
    {T E Y M : Finset (Sym2 V)} {c : V → V → C} {e : Sym2 V}
    {i j : Bool} {x y : V} {k d K : ℕ}

variable {b : Sym2 V → Bool} {α : ℝ} {f : Sym2 V → ℝ} {p : C}

variable {P : Finset (Sym2 V)} {B : Finset ↥P} {a : V → V → ℕ}
    {m : ℝ} {g l : ℕ} {cost : Bool → ℕ}

open Transfer Protect Signs Scale

variable {L N : SimpleGraph V} {J : Type*} [Fintype J] {μ : J → V → ℝ} {w : J → ℝ}
    {r : V → ℕ} {u : ℕ} {Z : Bool → Finset (Sym2 V)}

open Real

variable {δ : ℝ}

open Payment.Coarse

def Bound (H : SimpleGraph V) (E : Finset (Sym2 V)) (X : Finset V)
    (d k l : ℕ) (b : ℝ) :=
  ∀ x, (degIn (portion H E) X x : ℝ) ≤ (b + Splitting.toll d l) * k

theorem kernel_gain (h : Steady G H N U X d (2*k) l m δ a o T E)
    (r : Ranks G H d a) (hn : N ≤ G)
    (hel : Eligible G N P d) (hz : Round G N P (fun _ : Empty => fun _ => 0) ∅ d B)
    (hb : Preserved G H d a E (lifted U o H E) original X (kernelDegree U o H E)
      (girth d) l m ((2*k:ℕ):ℝ) (1/2) (Y ∩ E) j) (v : V) :
    (degIn (portion H (Y ∩ E)) (X ∪ Transfer.blocked N B) v:ℝ) ≤
      1/2 * degIn (portion H E) X v + 4*(k:ℝ)/log d^2 + 8 := by
  have he : Y ∩ E ⊆ kernelSet H U := inter_subset_right.trans h.kernel
  by_cases hv : v ∈ U
  · let z : ↥U := ⟨v,hv⟩
    have hu (b) := obstacle_step hz h.kernel r.sub hn j (z,b) hel hb
    have hl := add_le_add (hu false) (hu true)
    rw [block_piece he,block_piece he,block_piece h.kernel,block_piece h.kernel,
      ← Nat.cast_add,Balance.piece_count] at hl
    have hg : (degIn (portion H E) X v : ℝ) =
        ((Balance.piece ((portion H E).neighborFinset z.val ∩ X) (o z.val) false).card : ℝ)
        + (Balance.piece ((portion H E).neighborFinset z.val ∩ X) (o z.val) true).card := by
      rw [← Nat.cast_add,Balance.piece_count]
      rfl
    have hi (b : Bool) : kernelDegree U o H E (z,b) ≤ 2*(k:ℝ) := by
      rw [← kernel_card h.kernel (h.directed.sub h.set)]
      exact_mod_cast (card_le_card (occupied_sub h.set)).trans (h.quota.size _ _)
    have hq (b) := div_le_div_of_nonneg_right (hi b) (sq_nonneg (log d))
    rw [show share (1/2) j = 1/2 by cases j <;> norm_num [share,Sampling.coin]] at hl
    rw [hg]
    unfold degIn
    simp only [div_eq_mul_inv] at hl ⊢
    have hp := hq false
    have ht := hq true
    simp only [div_eq_mul_inv] at hp ht
    linarith! only [hl,hp,ht]
  · have hh : degIn (portion H (Y ∩ E)) (X ∪ Transfer.blocked N B) v ≤
        (portion H (Y ∩ E)).degree v := card_le_card inter_subset_left
    rw [outside_zero he hv] at hh
    rw [Nat.eq_zero_of_le_zero hh,Nat.cast_zero]
    positivity

end LinearArboricity.Channel
