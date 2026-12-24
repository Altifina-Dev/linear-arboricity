import LinearArboricity.TestBudget

/-! Selection bounds for all four kinds of tests in §9.1.3. -/

open Real Finset
open scoped Classical

namespace LinearArboricity.Fragments
open TagTest Sampling LocalLemma Cut

universe u

variable {W V L : Type u} [Fintype W] [Fintype V] [Fintype L]
    {J I E : Type*} [Fintype J] [Fintype I] {U : L → Type*} [∀ l, Fintype (U l)]
    {k K r t d N R A b : ℝ} {M : ∀ l, V → U l → ℝ} {cap : J → ℝ} {j : L → J}
    {T : J → I → V → Finset E} {name : E → W}

structure Regime (k K d R N : ℝ) (cap : J → ℝ) : Prop extends Range R d where
  group : k ≤ d
  stage : R^5 ≤ K
  capSize : ∀ l, cap l ≤ R
  lo : 0 ≤ N
  hi : N ≤ width R

variable {g : L → V → ℝ} {Y : L → Finset V} {s : L → ℝ} {P : L → Finset J} {i : L → I}

theorem Law.scalars (h : Law T name k K cap N) (bit : E → Bool) (z : Regime k K d R N cap)
    (hj : Rows j (width R)) (hv : ∀ l, TagTest.Vector (Y l) (g l) (s l) A)
    (hs : ∀ l, R^5 ≤ s l) (ha : 0 < A) (i : L → I) :
    Checked d (fun x => ∀ l, ¬ A/R*s l <
      |∑ v, g l v * inc (co T name bit (j l) (i l)) k x v|) := by
  have hr := zero_lt_one.trans_le z.one
  have hh (l) := z.scalar (hs l) (h.bound (j l)) (z.capSize _) z.group
  exact h.linear bit (z.spend z.hi) hj hv (fun l => (pow_pos hr _).trans_le (hs l)) ha hr
    (fun l => (hh l).1) (fun l => (hh l).2) i

theorem Law.pairs_ok (h : Law T name k K cap N) (bit : E → Bool) (z : Regime k K d R N cap)
    (hj : Rows j (width R)) (u v : L → V) :
    Checked d (fun x => ∀ l, ¬ K/R < |pairs (co T name bit (j l)) k (u l) (v l) x -
      bias (co T name bit (j l)) k (u l) (v l)|) := by
  have hr := zero_lt_one.trans_le z.one
  have hh (l) := z.pair z.stage (h.bound (j l)) (z.capSize _)
  exact h.product bit (z.spend z.hi) hj hr (fun l => (hh l).1) (fun l => (hh l).2) u v

theorem Law.families_ok (h : Law T name k K cap N) (bit : E → Bool)
    (z : Regime k K d R N cap)
    (hj : ∀ p, ((univ.filter fun l => p ∈ P l).card : ℝ) ≤ width R)
    (hl : Limited T name b) (hb : 1 ≤ b) (hcap : ∀ j, cap j ≤ b)
    (hp : ∀ l, (P l).Nonempty) (hw : ∀ l, 0 < s l)
    (hs : ∀ l, ∑ v, ∑ j ∈ P l, ((T j (i l) v).card : ℝ) ≤ 4*k*s l)
    (hsize : ∀ l, ((P l).card : ℝ) ≤ R) (hmin : ∀ l, d*(P l).card ≤ s l * R) :
    Checked d (fun x => ∀ l, ¬ 2*b*s l*k^(-(3 : ℝ)/4) <
      energy (fun v z => ∑ j ∈ P l, co T name bit j (i l) v z) k x) := by
  have hh (l) := z.family h.pos z.group hb
    (show (1:ℝ) ≤ (P l).card by exact_mod_cast card_pos.mpr (hp l))
    (hsize l) (hmin l)
  exact h.families bit (z.spend z.hi) hj hl (zero_lt_one.trans_le hb) hcap hp hw hs
    (fun l => (hh l).1) (fun l => (hh l).2)

theorem Law.matrix_ok (h : Law T name k K cap N) (bit : E → Bool) (z : Regime k K d R N cap)
    (i : L → I) (hj : Rows j (width R)) (m : L → ℕ)
    (hM : ∀ l, Bounds (M l) r t) (hr : 36 ≤ r) (hc : ∀ p, cap p ≤ r^8)
    (ht : R^4 ≤ √t) (hs : r^22 ≤ R) :
    Checked d (fun x => ∀ l, Tests (M l) r t (m l)
      (inc (co T name bit (j l) (i l)) k x)) := by
  have hr' : 1 ≤ r := by linarith
  have hx := z.matrix z.hi z.lo hr' ht hs
  have hd := z.dpos
  obtain ⟨A,f,Y,X,w,a,b,c,hp,hu,hv,he⟩ :=
    h.cuts bit i hj (exp_pos _).le m hM hr hc (by unfold allowance; positivity)
      (z.cut (zero_le_one.trans h.pos) z.group hr' hs ht)
  exact ⟨A,f,Y,X,w,a,b,c,hp,hu,fun j => (hv j).trans hx,he⟩

end LinearArboricity.Fragments
