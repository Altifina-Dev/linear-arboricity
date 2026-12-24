import LinearArboricity.ChannelRecord
import LinearArboricity.TraceGrowth

/-! Side differences of unreoriented groups. Until the separation
rounds all charges arise from marks and there are no defects. -/

open Finset
open scoped Classical

namespace LinearArboricity.Channel
open Fragments Body Scale Payment

universe u

variable {V J I U : Type u} [Fintype V] [Fintype J] [Fintype I] [Fintype U]
    {l : Labels U J I V} {d K r n : ℕ} {D : J → Task V K} {q t k : ℝ} {X Y : Finset V}
    {M : J → V → ℕ} {w : U → Bool} {a b : ℝ}

def Accounts (D : J → Task V K) (l : Labels U J I V) (d r : ℕ) :=
  ∀ j, ∃ m : ℝ, Trace (loss l j) univ 0 r m 0 ∧ m ≤ r * (2*baseMass d (D j).J)

omit [Fintype I] [Fintype J] [Fintype V] in
theorem loss_pos (l : Labels U J I V) (j : J) (i : I) : 0 ≤ loss l j i :=
  sum_nonneg fun _ _ => Int.cast_nonneg.mpr (abs_nonneg _)

omit [Fintype J] in
theorem Accounts.start [Unique I] (h : ∀ j i, loss l j i = 0) : Accounts D l d 0 := by
  intro j
  refine ⟨0,?_,by simp⟩
  rw [show (univ : Finset I) = {default} from by ext i; simp [Subsingleton.elim i default]]
  exact .leaf _ (by simp [h])

theorem Accounts.step (p : Accounts D l d r) (hw : CheckedTags D l X q t k d n w) :
    Accounts D (l.branch w) d (r+1) := by
  intro j
  obtain ⟨m,hm,hu⟩ := p j
  obtain ⟨z,hz,hz',hs⟩ := hw.trace j
  have he (i) : HubSplit (loss l j i) |loss (l.branch w) j (i,true)|
      |loss (l.branch w) j (i,false)| (z i) 0 := by
    simpa only [abs_of_nonneg (loss_pos _ _ _)] using hs i
  have hx := hm.grow (loss (l.branch w) j) z (fun _ => 0) hz (by intro; norm_num) he
  refine ⟨m + ∑ i, z i,by simpa using hx,?_⟩
  rw [Nat.cast_add,Nat.cast_one,add_mul,one_mul]
  exact add_le_add hu hz'

end LinearArboricity.Channel
