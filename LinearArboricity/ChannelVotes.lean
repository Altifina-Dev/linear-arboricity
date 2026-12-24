import LinearArboricity.ChannelChild

/-! The two signed hub differences. Coordinates are indexed by
tag direction, and the negative of one coordinate accounts for
the reversal of the bipartition at the second hub. -/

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

variable (l a)

noncomputable def votes (j : J) (i : I) (b d : Bool) :=
  univ.filter (fun x => l.col x = j ∧ l.grp x = i ∧ l.half x = b ∧ l.dir x = d)

noncomputable def diff (j : J) (i : I) (b : Bool) : ℤ :=
  ((votes l j i b true).card : ℤ) - (votes l j i b false).card

noncomputable def loss (j : J) (i : I) : ℝ :=
  ∑ b, ((|diff l j i b| : ℤ) : ℝ)

omit [Fintype I] [Fintype J] [Fintype V] in
theorem votes_branch (w : U → Bool) (j : J) (i : I) (b d t : Bool) :
    votes (l.branch w) j (i,t) b d = piece (votes l j i b d) w t := by
  ext x
  simp [votes,Labels.branch,Labels.half,piece]
  tauto

omit [Fintype I] [Fintype J] [Fintype V] in
theorem diff_sum (w : U → Bool) (j : J) (i : I) (b : Bool) :
    diff (l.branch w) j (i,true) b + diff (l.branch w) j (i,false) b = diff l j i b := by
  simp only [diff,votes_branch]
  have ha := piece_count (votes l j i b true) w
  have hb := piece_count (votes l j i b false) w
  omega

omit [Fintype C] [Fintype J] in
theorem tally_hub (g : Arc V I U → ℝ) (j : J) (i : I) (b d : Bool) :
    tally (pos l a d) g (atHub C j i b) =
    ∑ y ∈ votes l j i b (!d), g (.inr y) := by
  have he (y : U) : pos l a d (.inr y) = atHub C j i b ↔
      l.col y = j ∧ l.grp y = i ∧ l.half y = b ∧ l.dir y = !d := by
    cases hd : l.dir y <;> cases d <;> simp [pos,hd,atTag,atHub] <;> tauto
  rw [tally,Fintype.sum_sum_type]
  simp only [he,votes,sum_filter]
  have hu (e : I × Sym2 V) : pos l a d (.inl e) ≠ atHub C j i b := by
    rcases e with ⟨i,e⟩
    simp [pos,atHub]
  simp only [hu,if_false,sum_const_zero,zero_add]

omit [Fintype C] [Fintype J] in
theorem net_value (A : I → Finset (Sym2 V)) (f : I → Sym2 V → ℝ)
    (j : J) (i : I) (b : Bool) :
    net (pos l a false) (pos l a true) (values A f) (atHub C j i b) =
      (diff l j i b : ℝ) / 2 := by
  rw [net_eq,tally_hub,tally_hub]
  simp [values,diff]
  ring

end LinearArboricity.Channel
