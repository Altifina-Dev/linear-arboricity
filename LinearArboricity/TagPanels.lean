import LinearArboricity.CheckedLaw
import LinearArboricity.CutBatch

/-! A level tests both sides of every cut matrix together with the
ordinary tests. Only the column type needs to be restricted in size. -/

open Finset Real
open scoped Classical

namespace LinearArboricity.Fragments
open TagTest Sampling LocalLemma Cut

universe u

variable {W V L : Type u} [Fintype W] [Fintype V] [Fintype L]
    {J I E : Type*} [Fintype J] [Fintype I] {U : L → Type*} [∀ l, Fintype (U l)]
    {k K r t D N n : ℝ} {M : ∀ l, V → U l → ℝ} {cap : J → ℝ} {j : L → J}
    {T : J → I → V → Finset E} {name : E → W}

variable {A : L → Finset V} {B : ∀ l, ↥(A l) → U l → ℝ}

omit [Fintype L] in
theorem panel_data {m : V → W → ℕ} {c : V → W → ℝ} {b : ℝ}
    (h : Data m c k b) (A : Finset V) :
    Data (fun v : ↥A => m v.val) (fun v => c v.val) k b := by
  refine ⟨h.pos,h.bound,fun v => h.coeff v.val,fun v => h.rows v.val,?_⟩
  intro w
  have hh : ∑ v ∈ A, (m v w : ℝ) ≤ b :=
    (sum_le_sum_of_subset_of_nonneg (subset_univ A) (fun _ _ _ => Nat.cast_nonneg _)).trans
      (h.cols w)
  rw [← sum_attach A] at hh
  exact hh

set_option maxHeartbeats 600000 in
theorem Law.panels (h : Law T name k K cap N) (bit : E → Bool) (i : L → I)
    (hj : Rows j n) (hn : 0 ≤ n) (m : L → ℕ)
    (hM : ∀ l, Bounds (B l) r t) (hr : 36 ≤ r) (hc : ∀ p, cap p ≤ r^8)
    (hd : 0 ≤ D) (hrow : ∀ l : ℕ, 0 < l → testWeight r t l ≤
      exp (-(1+2*(2*(r*l*√t)*(2*k))*D))) :
    RootTests (fun _ : W => coin (1/2))
      (fun x => ∀ l, Tests (B l) r t (m l) (fun v => inc (co T name bit (j l) (i l)) k x v.val))
      (N*n * exp (-(√t/(2*r^22)))) D := by
  let X := fun l w => j l ∈ sites T name w
  have hx (w) : ((univ.filter fun l => X l w).card : ℝ) ≤ N*n := by
    let A (p : J) := univ.filter (fun l => j l = p)
    have hh : univ.filter (fun l => X l w) ⊆ (sites T name w).biUnion A := by
      intro l hl
      exact mem_biUnion.mpr ⟨j l,(mem_filter.mp hl).2,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
    refine le_trans (Nat.cast_le.mpr ((card_le_card hh).trans card_biUnion_le)) ?_
    rw [Nat.cast_sum]
    apply (sum_le_sum (s := sites T name w) (fun p _ => hj p)).trans
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (h.site_count w) hn
  let p := fun _ : W => coin (1/2)
  let Q := fun l x => Tests (B l) r t (m l) (fun v => inc (co T name bit (j l) (i l)) k x v.val)
  have he (l) (v : ↥(A l)) (w) (hw : 0 < uses T name (j l) (i l) v w) : X l w :=
    mem_filter.mpr ⟨mem_univ _,i l,v,hw⟩
  let pack : ∀ l, LocalBatch p (Q l) (exp (-(√t/(2*r^22)))) D (X l) :=
    fun l => cutBatch (hM l) (panel_data ((h.level bit (j l)).data (i l)) (A l))
      hr h.pos (hc (j l)) (m l) hd (he l) hrow
  refine LocalBatch.all (X := X) (P := Q) pack (exp_pos _).le hd ?_
  intro w
  convert hx w using 2
  congr 2

theorem Law.panels_ok (h : Law T name k K cap N) (bit : E → Bool) (z : Regime k K d R N cap)
    (i : L → I) (hj : Rows j (width R)) (m : L → ℕ)
    (hM : ∀ l, Bounds (B l) r t) (hr : 36 ≤ r) (hc : ∀ p, cap p ≤ r^8)
    (ht : R^4 ≤ √t) (hs : r^22 ≤ R) :
    Checked d (fun x => ∀ l, Tests (B l) r t (m l)
      (fun v => inc (co T name bit (j l) (i l)) k x v.val)) := by
  have hr' : 1 ≤ r := by linarith
  have hx := z.matrix z.hi z.lo hr' ht hs
  have hd := z.dpos
  obtain ⟨A,f,Y,X,w,a,b,c,hp,hu,hv,he⟩ :=
    h.panels bit i hj (exp_pos _).le m hM hr hc (by unfold allowance; positivity)
      (z.cut (zero_le_one.trans h.pos) z.group hr' hs ht)
  exact ⟨A,f,Y,X,w,a,b,c,hp,hu,fun j => (hv j).trans hx,he⟩

end LinearArboricity.Fragments
