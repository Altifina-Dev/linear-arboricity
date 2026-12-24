import LinearArboricity.WaitingHalveFee
import LinearArboricity.PaymentEndLabels
import LinearArboricity.TurnExpenses
import LinearArboricity.HubConverse

/-! Side charges at the activated levels. The active set here
contains tags of large expanders as well. -/

open Finset SimpleGraph Real
open scoped Classical

namespace LinearArboricity.Channel.Turn
open Fragments Payment Body Terminal.Project Scale

universe u

variable {V J I U : Type u} [Fintype V] [Fintype J] [Fintype I] [Fintype U]
    {l : Labels U J I V} {H : I → SimpleGraph V} {k d K r m c : ℕ}
    {D : J → Task V k} {a q t : ℝ} {M : J → V → ℕ} {w : U → Bool}

omit [Fintype J] [Fintype I] in
lemma tilt_part (l : Labels U J I V) (w : U → Bool) (j : J) (i : I) (b : Bool) :
    tilt (l.branch w) j (i,b) = branch (bundle l.tags j i) l.flag w b := by
  rw [← (l.branch w).diff, branch, l.branch_tags]
  have he : bundle (branchTags l.tags w) j (i,b) =
      (bundle l.tags j i).filter (fun z => w z = b) := by
    ext z
    simp [bundle_mem,branchTags]
  rw [he]
  rfl

noncomputable def marking (l : Labels U J I V) (w : U → Bool) (j : J) (i : I) :=
  (Terminal.Project.charge (chosen_at l.tags (fun _ => False) l.flag) l.flag w (j,i) : ℝ)

lemma marking_pos (l : Labels U J I V) (w : U → Bool) (j : J) (i : I) :
    0 ≤ marking l w j i := Int.cast_nonneg.mpr (charge_nonneg _ _ _ _)

lemma marking_split (l : Labels U J I V) (w : U → Bool) (j : J) (i : I) :
    HubSplit (skew l j i) |skew (l.branch w) j (i,true)|
      |skew (l.branch w) j (i,false)| (marking l w j i) 0 := by
  have he := (chosen_active l.tags (fun _ => False) l.flag (j,i) (by simp)).spread w
  have hu : skew (l.branch w) j (i,true) + skew (l.branch w) j (i,false) ≤
      skew l j i + marking l w j i := by
    rw [skew,skew,skew,← l.diff,tilt_part,tilt_part,marking,Terminal.Project.charge,chosen_hub l.distinct,
      ← Int.cast_add,← Int.cast_add,Int.cast_le]
    exact he
  rw [abs_of_nonneg (skew_pos _ _ _),abs_of_nonneg (skew_pos _ _ _)]
  have hp := marking_pos l w j i
  exact HubSplit.of_spread (skew_pos _ _ _) (by simpa) (by
    linarith only [hu,skew_pos (l.branch w) j (i,false)]) (by
    linarith only [hu,skew_pos (l.branch w) j (i,true)]) (by linarith only [hu,hp])

lemma Expenses.halve (h : Expenses D (skew l) d r m a)
    (hu : ∀ j, ∑ i, Terminal.Project.charge (chosen_at l.tags (fun _ => False) l.flag) l.flag w (j,i) ≤
      2 * (⌈(((Fragments.tagsAt l.tags j).card:ℝ) + Fintype.card I)/(d:ℝ)^3⌉₊ : ℤ))
    (hf : ∀ j, (2:ℝ)*⌈(((Fragments.tagsAt l.tags j).card:ℝ) + Fintype.card I)/(d:ℝ)^3⌉₊ ≤
      4*baseMass d (D j).J) :
    Expenses D (skew (l.branch w)) d (r+1) m a := by
  intro j
  obtain ⟨z,t,hz,hm,ht⟩ := h j
  have he := hz.grow _ (marking l w j) (fun _ => 0) (marking_pos l w j)
    (by intro i; norm_num) (marking_split l w j)
  refine ⟨_,t,by simpa using he,?_,ht⟩
  rw [Nat.cast_succ,add_mul,one_mul]
  refine add_le_add hm (le_trans ?_ (hf j))
  simpa only [marking,Int.cast_sum,Int.cast_mul,Int.cast_ofNat,Int.cast_natCast] using
    (Int.cast_le (R := ℝ)).mpr (hu j)

end LinearArboricity.Channel.Turn
