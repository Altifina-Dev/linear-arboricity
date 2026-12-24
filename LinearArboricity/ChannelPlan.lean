import LinearArboricity.ChannelRead

/-! The integer choices restrict to a genuine split of the live edges.
Outside the live set both the assigned value and its rounding vanish. -/

open Finset
open scoped Classical

namespace LinearArboricity.Channel
open Fragments Balance Splitting Signs

universe u

variable {V J I U C : Type u} [Fintype V] [Fintype J] [Fintype I] [Fintype U]
    [Fintype C]

variable (l : Labels U J I V) (a : I → Bool → Sym2 V → V × C)
    {A : I → Finset (Sym2 V)} {f : I → Sym2 V → ℝ}

variable {l a} {z : Arc V I U → ℤ} {B : Node V J I C → ℤ}

def Plan (l : Labels U J I V) (a : I → Bool → Sym2 V → V × C)
    (A : I → Finset (Sym2 V)) (f : I → Sym2 V → ℝ)
    (z : Arc V I U → ℤ) (B : Node V J I C → ℤ) :=
  TwoLevels (pos l a false) (pos l a true) collect (values A f) hub (fun v => (B v : ℝ)) z

def pick (z : Arc V I U → ℤ) (i : I) (e : Sym2 V) := decide (z (.inl (i,e)) = 1)

omit [Fintype C] [Fintype J] in
theorem Plan.decides (h : Plan l a A f z B) (i : I) :
    Decides (A i) (f i) (pick z i) := by
  intro e he
  have hh : values (U := U) A f (.inl (i,e)) = f i e := if_pos he
  have hz (ha : f i e = 0 ∨ f i e = 1) :
      (z (.inl (i,e)) : ℝ) = f i e :=
    (h.fixed _ (by rw [hh]; exact ha)).trans hh
  constructor
  · intro h'
    have h₀ : z (.inl (i,e)) = 0 := by exact_mod_cast (hz (Or.inl h')).trans h'
    simp [pick,h₀]
  · intro h'
    have h₁ : z (.inl (i,e)) = 1 := by exact_mod_cast (hz (Or.inr h')).trans h'
    simp [pick,h₁]

omit [Fintype C] [Fintype J] in
theorem Plan.realizes (h : Plan l a A f z B) (i : I) :
    Realizes (A i) (fun e => z (.inl (i,e))) (pick z i) := by
  intro e
  by_cases he : e ∈ A i
  · rcases h.binary (.inl (i,e)) with hz|hz <;> simp [masked,pick,he,hz]
  · have hh : values (U := U) A f (.inl (i,e)) = 0 := if_neg he
    simpa [masked,he] using (h.fixed _ (Or.inl hh)).trans hh

omit [Fintype C] [Fintype J] in
theorem Plan.fair (h : Plan l a A f z B) (i : I) (v : V) (b : Bool) (c : C) :
    Fair (Balance.fiber (A i) (a i b) (v,c)) (f i) (pick z i) := by
  have hh := h.bin (regular i v b c)
  rw [h.exact _ rfl,add_zero,net_regular,net_regular,← mul_sub,abs_mul] at hh
  have he : |(if b then (-1:ℝ) else 1)| = 1 := by cases b <;> simp
  rw [he,one_mul] at hh
  change |tally (a i b) (fun e => (z (.inl (i,e)) : ℝ)) (v,c) -
    tally (a i b) (masked (A i) (f i)) (v,c)| < 1 at hh
  rw [(h.realizes i).tally,tally_mask] at hh
  exact Balance.fair hh

end LinearArboricity.Channel
