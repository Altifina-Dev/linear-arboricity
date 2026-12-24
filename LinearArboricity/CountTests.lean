import LinearArboricity.TagChoose

/-! Record the effect of the tests on actual counts. This formulation
allows a new indexing set of tags at every split. -/

open Finset
open scoped Classical

namespace LinearArboricity.Fragments
open TagTest Scale Payment

universe u

variable {V J I W : Type u} [Fintype V] [Fintype J] [Fintype I] [Fintype W]
    {E : Type*} {T : J → I → V → Finset E} {name : E → W} {bit : E → Bool}
    {x : W → Bool} {N k q t : ℝ} {d K n : ℕ} {D : J → Task V K} {X : Finset V}
    {A : J → I → V → ℕ} {B : J → I × Bool → V → ℕ}

noncomputable def density (A : J → I → V → ℕ) (k : ℝ) (j : J) (i : I) (v : V) :=
  (A j i v : ℝ) / (2*k)

noncomputable def joint (A : J → I → V → ℕ) (k : ℝ) (j : J) (u v : V) :=
  ∑ i, score k (A j i u) (A j i v)

structure Counts (T : J → I → V → Finset E) (name : E → W) (bit : E → Bool)
    (x : W → Bool) (A : J → I → V → ℕ) (B : J → I × Bool → V → ℕ) : Prop where
  old : ∀ j i v, A j i v = (T j i v).card
  next : ∀ j i v b, B j (i,b) v = child T name bit x j i v b

omit [Fintype V] [Fintype J] [Fintype I] [Fintype W] in
theorem Counts.add (h : Counts T name bit x A B) (j : J) (i : I) (v : V) :
    B j (i,true) v + B j (i,false) v = A j i v := by
  rw [h.next,h.next,h.old,child_sum]

omit [Fintype V] [Fintype J] [Fintype I] in
theorem Counts.change (h : Counts T name bit x A B) (k : ℝ) (j : J) (i : I) (v : V)
    (b : Bool) :
    density B (k/2) j (i,b) v - density A k j i v =
      sign b * inc (co T name bit j i) k x v := by
  rw [density,density,h.next,h.old,show 2*(k/2)=k by ring]
  exact child_change T name bit x j i v b k

omit [Fintype V] [Fintype J] in
theorem Counts.pair (h : Counts T name bit x A B) (k : ℝ) (j : J) (u v : V) :
    joint B (k/2) j u v = joint A k j u v + pairs (co T name bit j) k u v x := by
  rw [joint,Fintype.sum_prod_type,joint]
  simp only [h.next,h.old]
  exact child_pairs T name bit x j u v k

omit [Fintype J] in
theorem Counts.scalar (h : Counts T name bit x A B)
    (a : LevelTests D d q t k X T name bit x)
    (j : J) (i : I) (b : Bool) {Y : Finset V} {s : ℝ} {g : V → ℝ}
    (hy : (D j).Region q t Y s) (hg : (D j).Coefficient d g) (r : Bool) :
    |∑ v, TagTest.restrict (zone X Y r) g v *
      (density B (k/2) j (i,b) v - density A k j i v)| ≤ L2 d ^ 12 / L4 d * s := by
  simp_rw [h.change]
  cases b
  · simpa [sign,sum_neg_distrib] using a.scalar j i Y s hy g hg r
  · simpa [sign] using a.scalar j i Y s hy g hg r

noncomputable def family (A : J → I → V → ℕ) (k : ℝ) (P : Finset J) (i : I) (v : V) :=
  ∑ j ∈ P, density A k j i v

omit [Fintype I] [Fintype J] in
theorem Counts.square (h : Counts T name bit x A B) {w : J → ℝ} {a : ℝ}
    (b : Families T name bit w k a n x)
    (i : I) (r : Bool) {P : Finset J} (hp : P.card ≤ n) :
    ∑ v, (family B (k/2) P (i,r) v - family A k P i v)^2 ≤
      2*a*(∑ j ∈ P, w j)*k^(-(3:ℝ)/4) := by
  apply le_trans _ (b i P hp)
  apply le_of_eq
  unfold Fragments.square raised family
  apply sum_congr rfl
  intro v _
  rw [← sum_sub_distrib]
  simp_rw [h.change]
  rw [← mul_sum,mul_pow,show sign r ^ 2 = 1 by cases r <;> norm_num [sign],one_mul]

end LinearArboricity.Fragments
