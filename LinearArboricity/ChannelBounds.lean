import LinearArboricity.ChannelCapacity

/-! Child capacities with an arbitrary number of tags per vertex.
Removed edges contribute no child position. -/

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

variable {T E : I → Finset (Sym2 V)} {o : I → V → V → Bool}
    {M : Finset (Sym2 V)} {c : I → V → V → C}
    {k : ℕ} {D : Node V J I (Option C) → ℤ}

open Potential

def Fits (l : Labels U J I V) (T : I → Finset (Sym2 V)) (o : I → V → V → Bool)
    (k : ℕ) :=
  ∀ i v b, (occupied (T i) (o i) v b).card + (stripe l i v b).card ≤ k

noncomputable def bins (E : I → Finset (Sym2 V)) (o : I → V → V → Bool)
    (c : I → V → V → C) (i : I) := code (E i) (o i) (c i)

noncomputable def sets (T : I → Finset (Sym2 V)) (M : Finset (Sym2 V)) :=
  fun i => T i \ M

omit [Fintype C] [Fintype J] in
theorem Plan.bound (h : Plan l (bins E o c) (sets T M) f z D)
    (hs : ∀ i, E i ⊆ T i) (hq : Fits l T o (2*k))
    (hf : ∀ i, Flow (E i) M (o i) (1/2) (f i)) (i : I) (v : V) (b d : Bool) :
    (occupied (piece (T i \ M) (pick z i) d) (o i) v b).card +
      (piece (stripe l i v b) (mark z) d).card ≤ k := by
  apply h.capacity i v b d
  unfold bins sets
  rw [code_vertex]
  obtain ⟨t,ht,ht'⟩ := (hf i).totals v b
  have hc : ∀ e ∈ occupied (T i) (o i) v b, e ∉ occupied (E i) (o i) v b → f i e = 1/2 :=
    fun e he hm => (hf i).other _ (fun hE =>
      hm (mem_occupied.mpr ⟨hE,(mem_occupied.mp he).2⟩))
  have hg := target_capacity (occupied_sub (hs i)) ht (by norm_num) hc ht' d
  rw [show share (1/2) d = 1/2 by cases d <;> norm_num [share,Sampling.coin]] at hg
  have hh : ((occupied (T i) (o i) v b).card : ℝ) + (stripe l i v b).card ≤ 2*k := by
    exact_mod_cast hq i v b
  linarith only [hg,hh]

omit [Fintype C] [Fintype J] in
theorem Plan.main (h : Plan l (bins E o c) (sets T M) f z D)
    (hs : ∀ i, E i ⊆ T i) (i : I) (v : V) (b : Bool) :
    Fair (occupied (E i) (o i) v b \ M) (f i) (pick z i) := by
  rw [← code_main (c := c i) (hs i)]
  exact h.fair i v b none

omit [Fintype C] [Fintype J] in
theorem Plan.extra (h : Plan l (bins E o c) (sets T M) f z D)
    (hm : ∀ i e, e ∈ T i → e ∈ M → e ∈ E i) (i : I) (v : V) (b : Bool) (x : C) :
    Fair (category (T i) (E i) (o i) (c i) v b x) (f i) (pick z i) := by
  rw [← code_other (hm i)]
  exact h.fair i v b (some x)

end LinearArboricity.Channel
