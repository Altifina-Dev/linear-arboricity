import LinearArboricity.Collect
import LinearArboricity.Euler

/-! Orienting the paired positions in §9 without an explicit pairing.
A half-unit on every arc is rounded simultaneously at vertices and bins. -/

open Finset
open scoped Classical

namespace LinearArboricity.Signs

open Balance

universe u v w

variable {V : Type u} {E : Type v} {C : Type w} [Fintype E]

def zeroEnd (g : Ends E V) (e : E) := g e false
def oneEnd (g : Ends E V) (e : E) := g e true

noncomputable def count (s : E → V) (x : V) := (univ.filter fun e => s e = x).card

theorem degree_eq (g : Ends E V) (x : V) :
    degree g univ x = count (zeroEnd g) x + count (oneEnd g) x := by
  simp [degree,inc,sum_add_distrib,count,zeroEnd,oneEnd]

theorem half_net (g : Ends E V) (x : V) :
    2 * (net (zeroEnd g) (oneEnd g) (fun _ => 1 / 2) x + count (oneEnd g) x) =
      (degree g univ x : ℝ) := by
  rw [net_eq,tally_const,tally_const,degree_eq,Nat.cast_add]
  unfold count
  ring

theorem half_integral (g : Ends E V) (he : EvenAt g univ) (x : V) :
    ∃ z : ℤ, net (zeroEnd g) (oneEnd g) (fun _ => 1 / 2) x = z := by
  obtain ⟨k,hk⟩ := he x
  refine ⟨(k : ℤ) - count (oneEnd g) x, ?_⟩
  have hh := half_net g x
  rw [hk,Nat.cast_mul,Nat.cast_ofNat] at hh
  rw [Int.cast_sub,Int.cast_natCast,Int.cast_natCast]
  linarith only [hh]

noncomputable def direction (f : E → ℤ) (e : E) := decide (f e = 0)

noncomputable def outgoing (g : Ends E V) (b : E → Bool) := count (fun e => g e (b e))

theorem out_net (g : Ends E V) {f : E → ℤ} (hf : ∀ e, f e = 0 ∨ f e = 1) (x : V) :
    (outgoing g (direction f) x : ℝ) =
      net (zeroEnd g) (oneEnd g) (fun e => (f e : ℝ)) x + count (oneEnd g) x := by
  have hh (s : E → V) : (count s x : ℝ) = tally s (fun _ => 1) x := by
    rw [tally_const,mul_one]; rfl
  unfold outgoing
  rw [hh,hh,tally,net,tally,← sum_add_distrib]
  refine sum_congr rfl fun e _ => ?_
  rcases hf e with he | he <;> simp only [direction,he,zeroEnd,oneEnd] <;>
    norm_num

theorem near_half {r : ℝ} {a : ℤ} {m n : ℕ}
    (hr : a = ⌊r⌋ ∨ a = ⌈r⌉) (h : (2 : ℝ) * ((a : ℝ) - r) = 2 * m - n) :
    2 * m ≤ n + 1 ∧ n ≤ 2 * m + 1 := by
  have hu : (a : ℝ) < r + 1 ∧ r < a + 1 := by
    rcases hr with rfl | rfl
    · exact ⟨(Int.floor_le _).trans_lt (by linarith),Int.lt_floor_add_one _⟩
    · exact ⟨Int.ceil_lt_add_one _,(Int.le_ceil _).trans_lt (by linarith)⟩
  have h1 : 2 * m < n + 2 := by
    exact_mod_cast (show 2 * (m : ℝ) < n + 2 by linarith)
  have h2 : n < 2 * m + 2 := by
    exact_mod_cast (show (n : ℝ) < 2 * m + 2 by linarith)
  omega

end LinearArboricity.Signs
