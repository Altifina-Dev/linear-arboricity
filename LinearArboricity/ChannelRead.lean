import LinearArboricity.Channel

/-! Read the totals at one bin of ordinary positions. -/

open Finset
open scoped Classical

namespace LinearArboricity.Channel
open Fragments Balance Splitting Signs

universe u

variable {V J I U C : Type u} [Fintype V] [Fintype J] [Fintype I] [Fintype U]
    [Fintype C]

variable (l : Labels U J I V) (a : I → Bool → Sym2 V → V × C)
    {A : I → Finset (Sym2 V)} {f : I → Sym2 V → ℝ}

def regular (i : I) (v : V) (b : Bool) (c : C) : Node V J I C :=
  (i,.inl (v,b,some c))

omit [Fintype C] [Fintype J] in
theorem tally_regular (g : Arc V I U → ℝ) (i : I) (v : V) (b d : Bool) (c : C) :
    tally (pos l a d) g (regular i v b c) =
    if d = b then tally (a i d) (fun e => g (.inl (i,e))) (v,c) else 0 := by
  have he (z : U) : pos l a d (.inr z) ≠ regular i v b c := by
    simp only [pos]
    split <;> simp [regular,atTag,atHub]
  rw [tally,Fintype.sum_sum_type]
  simp only [he,if_false,sum_const_zero,add_zero,Fintype.sum_prod_type]
  rw [Fintype.sum_eq_single i]
  · by_cases hd : d = b
    · simp [pos,regular,hd,tally,Prod.ext_iff]
    · simp [pos,regular,hd]
  · intro j hj
    simp [pos,regular,hj]

omit [Fintype C] [Fintype J] in
theorem net_regular (g : Arc V I U → ℝ) (i : I) (v : V) (b : Bool) (c : C) :
    net (pos l a false) (pos l a true) g (regular i v b c) =
    (if b then -1 else 1) * tally (a i b) (fun e => g (.inl (i,e))) (v,c) := by
  rw [net_eq,tally_regular,tally_regular]
  cases b <;> simp

noncomputable def stripe (i : I) (v : V) (b : Bool) :=
  univ.filter (fun z => l.grp z = i ∧ l.vtx z = v ∧ l.dir z = b)

def whole (i : I) (v : V) (b : Bool) : Outer V J I := (i,.inl (v,b))

omit [Fintype C] [Fintype J] in
theorem tally_whole (g : Arc V I U → ℝ) (i : I) (v : V) (b d : Bool) :
    tally (port l a d) g (whole i v b) =
    if d = b then tally (Prod.fst ∘ a i d) (fun e => g (.inl (i,e))) v +
      ∑ z ∈ stripe l i v b, g (.inr z) else 0 := by
  have he (z : U) : port l a d (.inr z) = whole i v b ↔
      d = b ∧ l.grp z = i ∧ l.vtx z = v ∧ l.dir z = b := by
    by_cases hz : l.dir z = d
    · simp [port,pos,hz,whole,collect,atTag,and_left_comm,and_comm]
    · simp [port,pos,hz,whole,collect,atHub]
      grind
  rw [tally,Fintype.sum_sum_type]
  simp only [he,Fintype.sum_prod_type]
  rw [Fintype.sum_eq_single i]
  · by_cases hd : d = b
    · simp [port,pos,collect,whole,hd,tally,stripe,sum_filter]
    · simp [port,pos,collect,whole,hd]
  · intro j hj
    simp [port,pos,collect,whole,hj]

end LinearArboricity.Channel
