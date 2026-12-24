import LinearArboricity.ChannelVotes
import LinearArboricity.HubConverse

/-! Side difference on a branch and the trace inequality at a split. -/

open Finset
open scoped Classical

namespace LinearArboricity.Channel
open Balance Splitting Signs

universe u

variable {V J I U C : Type u} [Fintype V] [Fintype J] [Fintype I] [Fintype U]
    [Fintype C]

variable (l : Labels U J I V) (a : I → Bool → Sym2 V → V × C)
    {A : I → Finset (Sym2 V)} {f : I → Sym2 V → ℝ}

variable {l a} {z : Arc V I U → ℤ} {B : Node V J I C → ℤ}

omit [Fintype C] [Fintype J] in
theorem Plan.net_diff (h : Plan l a A f z B) (j : J) (i : I) (b : Bool) :
    net (pos l a false) (pos l a true) (fun e => (z e : ℝ)) (atHub C j i b) =
      (diff (l.branch (mark z)) j (i,true) b : ℝ) := by
  rw [net_eq,tally_hub,tally_hub,h.mark_sum,h.mark_sum,diff,votes_branch,votes_branch]
  simp

omit [Fintype C] [Fintype J] in
theorem Plan.gap (h : Plan l a A f z B) (j : J) (i : I) (b : Bool) :
    |diff (l.branch (mark z)) j (i,true) b - diff (l.branch (mark z)) j (i,false) b| ≤
      2 * B (atHub C j i b) + 1 := by
  have hh := h.bin (atHub C j i b)
  rw [h.net_diff,net_value,← diff_sum l (mark z),Int.cast_add,abs_lt] at hh
  let L := diff (l.branch (mark z)) j (i,true) b
  let R := diff (l.branch (mark z)) j (i,false) b
  let c := B (atHub C j i b)
  have he : |(L : ℝ) - R| < 2*(c:ℝ) + 2 := by
    rw [abs_lt]
    constructor <;> linarith only [hh.1,hh.2]
  have hi : |L - R| < 2*c + 2 := by exact_mod_cast he
  change |L - R| ≤ 2*c+1
  omega

noncomputable def fee (B : Node V J I C → ℤ) (j : J) (i : I) :=
  ∑ b, (B (atHub C j i b) : ℝ)

omit [Fintype C] [Fintype J] in
theorem Plan.hubs (h : Plan l a A f z B) (hn : ∀ x, 0 ≤ B x) (j : J) (i : I) :
    Payment.HubSplit (loss l j i) (loss (l.branch (mark z)) j (i,true))
      (loss (l.branch (mark z)) j (i,false)) (fee B j i) 0 := by
  apply Payment.HubSplit.of_signs (diff (l.branch (mark z)) j (i,true))
    (diff (l.branch (mark z)) j (i,false)) (fun b => B (atHub C j i b)) _
    le_rfl le_rfl (fun _ => hn _) (le_of_eq (add_zero _).symm) (h.gap j i)
  simp only [diff_sum,Int.cast_sum,loss,le_refl]

end LinearArboricity.Channel
