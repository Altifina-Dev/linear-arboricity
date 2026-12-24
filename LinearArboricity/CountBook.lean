import LinearArboricity.PairLog
import LinearArboricity.CountTrail
import LinearArboricity.CountColumns

/-! The tests along all branches of one stage. Pair tests refer
to the entire level, the other tests to individual branches. -/

open Finset
open scoped Classical

namespace LinearArboricity.Fragments
open TagTest Scale Payment

universe u

variable {V J I W : Type u} [Fintype V] [Fintype J] [Fintype I] [Fintype W]
    {E : Type*} {T : J → I → V → Finset E} {name : E → W} {bit : E → Bool}
    {x : W → Bool} {N k q t : ℝ} {d K n : ℕ} {D : J → Task V K} {X : Finset V}
    {A : J → I → V → ℕ} {B : J → I × Bool → V → ℕ}

open Body

noncomputable def startDensity (K : ℕ) (M : J → V → ℕ) (j : J) (v : V) :=
  (M j v : ℝ) / (2*K)

noncomputable def opening (K : ℕ) (M : J → V → ℕ) (j : J) (u v : V) :=
  TagTest.score K (M j u) (M j v)

def Enough (A : J → I → V → ℕ) (k : ℝ) :=
  ∀ j i v, (A j i v : ℝ) ≤ 2*k

structure Book (D : J → Task V K) (M : J → V → ℕ) (d : ℕ) (q t : ℝ)
    (A : J → I → V → ℕ) (k : ℝ) (r : ℕ) : Prop where
  positive : 0 < k
  cost : Fintype.card I * k = K
  enough : Enough A k
  total : ∀ j v, ∑ i, A j i v = M j v
  outside : ∀ j v, v ∉ verts (D j).J → M j v = 0
  scalar : ∀ j i Y s, (D j).Region q t Y s → ∀ g, (D j).Coefficient d g →
    Along (TagTest.restrict Y g) s (L2 d^12) (L4 d)
      (startDensity K M j) r (density A k j i)
  pairs : ∀ j, PairLog d K (opening K M j) (joint A k j) r (Fintype.card I)
  cuts : ∀ j i a, Cut.Draw.Log (matrix (D j) d t a) (L3 d^9) t (Cut.testRange (D j).J d t)
    (fun v => share d (D j).J v) (fun v => density A k j i v.val) (4/Stage.minimum d) r

variable {M : J → V → ℕ} {r : ℕ}

omit [Fintype J] in
theorem Book.absent (h : Book D M d q t A k r) (j : J) (i : I) (v : V)
    (hv : v ∉ verts (D j).J) : A j i v = 0 := by
  apply Nat.eq_zero_of_le_zero
  rw [← h.outside j v hv,← h.total]
  exact single_le_sum (f := fun i => A j i v) (fun _ _ => Nat.zero_le _) (mem_univ i)

theorem Book.step (h : Book D M d q t A k r) (hh : Subjects D d q t)
    (hp : ∀ j, Panels (D j)) (he : Enough B (k/2))
    (p : Counts T name bit x A B) {cap : J → ℝ} (laws : Law T name k K cap N)
    (hc : ∀ j, cap j ≤ 2*L2 d^600)
    (a : LevelTests D d q t k X T name bit x) :
    Book D M d q t B (k/2) (r+1) := by
  refine ⟨half_pos h.positive,?_,he,?_,h.outside,?_,fun j => p.log laws a j (hc j) (h.pairs j),?_⟩
  · rw [Fintype.card_prod,Fintype.card_bool,Nat.cast_mul,Nat.cast_ofNat,← h.cost]
    ring
  · intro j v
    rw [Fintype.sum_prod_type,← h.total]
    exact sum_congr rfl fun i _ => by rw [Fintype.sum_bool,p.add]
  · rintro j ⟨i,b⟩ Y s hy g hg
    exact (h.scalar j i Y s hy g hg).step (p.scalar a j i b hy hg false)
  · rintro j ⟨i,b⟩ u
    have ht := (hh.matrix j u).time
    refine (h.cuts j i u).step ?_ (p.cuts a j i b u)
      (p.column a hh.large j i b u (hp j) ht (hh.sites j).expander)
    intro v
    have hold := density_bound h.positive (h.enough j i v.val)
    have hnew := density_bound (half_pos h.positive) (he j (i,b) v.val)
    unfold density
    rw [abs_le]
    constructor <;> linarith only [hold.1,hold.2,hnew.1,hnew.2,(hh.matrix j u).large]

end LinearArboricity.Fragments
