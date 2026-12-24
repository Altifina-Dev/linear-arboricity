import LinearArboricity.FullPrimeContextScale
import LinearArboricity.PaymentOrder

/-! Hypothesis (i) of Proposition 9.3 permits arbitrary orientations.
An outgoing edge cover suffices. We rank each smaller real ball by
peeling, keeping the factor two in the degree estimate. -/

open Finset SimpleGraph Real
open scoped Classical

namespace LinearArboricity.Payment.Prime

open Body Scale Splitting Terminal

universe u

variable {V : Type u} [Fintype V] {G H L M : SimpleGraph V}
    {X : Finset V} {p K : ℕ}

def LocalOrientations (G M : SimpleGraph V) (p : ℕ) :=
  ∀ x : V, CoverRows G (ball (G ⊔ M) x (radius p)) (p / L2 p ^ 10)

lemma order_on_balls (h : Transfer.Large K p) (hw : LargeWalk (p+2))
    (hdeg : ∀ v, G.degree v ≤ p) (hsub : H ≤ G)
    (hr : Transfer.Receiver (G ⊔ (L ⊔ M)) L M X) (ho : LocalOrientations G M p) :
    ∃ a, LocalOrder (G ⊔ (L ⊔ M)) H (p+2) a := by
  have hh : 2*((p:ℝ) / L2 p ^ 10) < 6*(↑(p+2:ℕ):ℝ) / L2 (p+2) ^ 10 := by
    have hp : 0 < L2 p := exp_pos _
    have hq : 0 < L2 (p+2) := exp_pos _
    rw [← mul_div_assoc,div_lt_div_iff₀ (by positivity) (by positivity)]
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left (scale_shift h) (by positivity)) ?_
    have hl : 4*(p:ℝ) < 6*(↑(p+2:ℕ):ℝ) := by
      push_cast
      linarith only [h.cover.pos]
    linarith only [mul_lt_mul_of_pos_right hl (pow_pos hp 10)]
  have hs (x : V) (Y : Finset V) (hy : Y ⊆ ball H x (radius p)) (hn : Y.Nonempty) :
      ∃ v ∈ Y, (degIn H Y v:ℝ) < 6*(↑(p+2:ℕ):ℝ) / L2 (p+2)^10 := by
    have ht : Y ⊆ ball (G ⊔ M) x (radius p) := by
      intro v hv
      obtain ⟨_,q,hq⟩ := mem_filter.mp (hy hv)
      exact mem_filter.mpr ⟨mem_univ _,q.mapLe (hsub.trans le_sup_left),by simpa using hq⟩
    obtain ⟨f,hf,hr⟩ := (ho x).sub hsub
    have hu : CoverRows H Y (p / L2 p^10) :=
      ⟨f,fun v hv => hf v (ht hv),fun v hv u hu => hr v (ht hv) u (ht hu)⟩
    exact hu.sparse hn hh
  obtain ⟨a,ha⟩ := Classical.axiomOfChoice (fun x =>
    Potential.sparse_orientation H (ball H x (radius p)) _ (hs x))
  refine ⟨a,?_,hsub.trans le_sup_left,?_,?_,?_,?_,?_⟩
  · intro v
    have hd := (degree_sup G (L ⊔ M) v).trans (Nat.add_le_add (hdeg v) (hr.linear.2 v))
    convert hd using 1
    congr 1
    exact Subsingleton.elim _ _
  · rw [Nat.add_sub_cancel]
    exact (radii_shift h hw).1
  · rw [Nat.add_sub_cancel]
    exact (radii_shift h hw).2.1
  · rw [Nat.add_sub_cancel]
    exact (radii_shift h hw).2.2
  · rw [Nat.add_sub_cancel]
    exact fun x => (ha x).1
  · rw [Nat.add_sub_cancel]
    exact fun x => (ha x).2

end LinearArboricity.Payment.Prime
