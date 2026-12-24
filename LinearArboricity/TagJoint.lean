import LinearArboricity.FullNeighborhood
import LinearArboricity.MatrixChoice
import LinearArboricity.TagIncidence

/-! All four types of tag tests at one level, with optional simultaneous extra exclusions. -/

open Finset SimpleGraph Real
open scoped Classical

namespace LinearArboricity.Fragments
open TagTest Body Scale Payment

universe u

variable {W V J I : Type u} [Fintype W] [Fintype V] [Fintype J] [Fintype I]
    {E : Type*} {T : J → I → V → Finset E} {name : E → W} {cap : J → ℝ}
    {d K : ℕ} {D : J → Task V K} {q t k N : ℝ}

open LocalLemma Sampling

structure Subjects (D : J → Task V K) (d : ℕ) (q t : ℝ) : Prop where
  large : Pool.Large d
  time : L4 d ^ 10 / 2 ≤ t
  minimum : Stage.minimum d ≤ K
  stage : K ≤ d
  sites : ∀ j, Sites (D j) d q t
  overlap : ∀ v, (univ.filter fun j => v ∈ verts (D j).J).card ≤ n0 d
  matrix : ∀ j a, Cut.Bounds (Fragments.matrix (D j) d t a) (L3 d ^ 9) t

structure LevelTests (D : J → Task V K) (d : ℕ) (q t k : ℝ) (X : Finset V)
    (T : J → I → V → Finset E) (name : E → W) (bit : E → Bool) (x : W → Bool) : Prop where
  scalar : ScalarOK D d q t k X T name bit x
  pairs : PairOK T name bit k K (L4 d) x
  cuts : MatrixOK D d t k T name bit x
  physical : Neighborhoods D d k X T name bit x

structure Room (T : J → I → V → Finset E) (D : J → Task V K) (k : ℝ) : Prop where
  fits : ∀ i v, ∑ j, ((T j i v).card : ℝ) ≤ 2*k
  tags : ∀ j i v, v ∉ verts (D j).J → T j i v = ∅

omit [Fintype W] in
theorem Law.fits (h : Law T name k K cap N) (hs : Subjects D d q t) :
    Fintype.card I ≤ d ∧ k ≤ d := by
  have hh : 1 ≤ (Fintype.card I : ℝ) := by
    have hu := h.positive.trans_eq h.cost.symm
    have hp : 0 < (Fintype.card I : ℝ) := pos_of_mul_pos_left hu (zero_le_one.trans h.pos)
    exact_mod_cast (show 1 ≤ Fintype.card I by exact_mod_cast hp)
  have he : Fintype.card I * k ≤ (d:ℝ) := h.cost.trans_le (Nat.cast_le.mpr hs.stage)
  exact ⟨Nat.cast_le (α := ℝ) |>.mp ((le_mul_of_one_le_right (Nat.cast_nonneg _) h.pos).trans he),
    (le_mul_of_one_le_left (zero_le_one.trans h.pos) hh).trans he⟩

omit [Fintype W] in
theorem Law.regime (h : Law T name k K cap N) (hs : Subjects D d q t)
    (hc : ∀ j, cap j ≤ L2 d ^ 600 + 2) (hn : 0 ≤ N) (hn' : N ≤ width (L4 d)) :
    Regime k K d (L4 d) N cap := by
  have hh := (Stage.minimum_bound d).trans (Nat.cast_le.mpr hs.minimum)
  refine ⟨scale_range hs.large,(h.fits hs).2,?_,?_,hn,hn'⟩
  · exact (pow_le_pow_right₀ hs.large.one (by decide : 5 ≤ 10)).trans hh
  · intro j
    exact (hc j).trans ((cap_scale hs.large).1.trans (cap_scale hs.large).2)

theorem Law.joint {P Q : (W → Bool) → Prop} {a : ℕ} {u : ℝ}
    (h : Law T name k K cap N) (hs : Subjects D d q t)
    (X : Finset V) (bit : E → Bool) (hc : ∀ j, cap j ≤ L2 d ^ 600 + 2)
    (z : Regime k K d (L4 d) N cap)
    (ht : ∀ j i v, v ∉ verts (D j).J → T j i v = ∅)
    (hp : Checked d P) (hq : DirectTests (fun _ : W => coin (1/2)) Q u a)
    (hu : u ≤ allowance d/4) (ha : (a : ℝ) ≤ (d:ℝ)^5) :
    ∃ x, LevelTests D d q t k X T name bit x ∧ P x ∧ Q x := by
  have hd := hs.large
  have hi := (h.fits hs).1
  obtain ⟨x,⟨hl,hy⟩,hr,hw,hp',hq'⟩ := four z.toRange
    (h.physical_scalars bit hd z hi hs.sites X hs.minimum hs.stage)
    (h.all_pairs bit hd z (fun j => (hs.sites j).size) ht)
    (h.all_matrices bit hd z hi hs.time hc hs.matrix) hp hq hu ha
  exact ⟨x,⟨hl,hr,hw,hy⟩,hp',hq'⟩

omit [Fintype W] in
theorem width_power {m : ℕ} (h : Pool.Large d) (hm : (m : ℝ) ≤ L2 d ^ 2000) :
    (d:ℝ)^m ≤ width (L4 d) :=
  (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr h.dom) _).trans (scale_width h hm)

/-- Include both the sample tests and the whole-family tests
in a single choice. Five tests each cost at most one eighth. -/
theorem Law.five {P Q : (W → Bool) → Prop}
    (h : Law T name k K cap N) (hs : Subjects D d q t)
    (X : Finset V) (bit : E → Bool) (hc : ∀ j, cap j ≤ L2 d ^ 600 + 2)
    (z : Regime k K d (L4 d) N cap)
    (ht : ∀ j i v, v ∉ verts (D j).J → T j i v = ∅)
    (hp : Checked d P) (hq : Checked d Q) :
    ∃ x, LevelTests D d q t k X T name bit x ∧ P x ∧ Q x := by
  have hd := hs.large
  have hi := (h.fits hs).1
  have hs' := h.physical_scalars bit hd z hi hs.sites X hs.minimum hs.stage
  have hp' := h.all_pairs bit hd z (fun j => (hs.sites j).size) ht
  have hw := h.all_matrices bit hd z hi hs.time hc hs.matrix
  have ha : 0 ≤ allowance d := by unfold allowance; positivity
  unfold Checked at hs' hp' hw hp hq
  obtain ⟨x,_,⟨⟨⟨⟨⟨hu,hv⟩,hl⟩,hm⟩,hx⟩,hy⟩⟩ :=
    ((((hs'.and hp').and hw).and hp).and hq).choose
      (fun _ => coin_pos (by norm_num) (by norm_num)) (fun _ => coin_sum _) (by linarith only [ha])
  exact ⟨x,⟨hu,hl,hm,hv⟩,hx,hy⟩

end LinearArboricity.Fragments
