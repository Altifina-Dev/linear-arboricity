import LinearArboricity.PaymentRemainder

/-! Stage reports are statements about colors at a future blocked set.
At each step retain the watched sets for all earlier reports and
allocate enough room for the rest of the transfers and payments. -/

open Finset SimpleGraph Real
open scoped Classical

namespace LinearArboricity.Payment
open Body Scale Waiting Splitting

universe u

variable {V : Type u} [Fintype V]
variable {b : Setup V} {i : b.Time} {s : Position b i.val}
    {A W : Finset (Finset V)} {J : SimpleGraph V} {v u : V}
    {c : ColorsAt b i s A}

def Loss (X Y : Finset V) (A : Finset (Finset V)) (r : ℝ) :=
  ∀ Z ∈ A, ((Z ∩ (Y \ X)).card : ℝ) ≤ r * Z.card

omit [Fintype V] in
lemma Loss.follow {X Y Z : Finset V} {r t : ℝ}
    (h : Loss X Y A r) (g : Loss Y Z A t) : Loss X Z A (r+t) := by
  intro B hb
  have he : B ∩ (Z \ X) ⊆ B ∩ (Y \ X) ∪ B ∩ (Z \ Y) := by
    intro v hv
    obtain ⟨hv,hy⟩ := mem_inter.mp hv
    obtain ⟨hz,hx⟩ := mem_sdiff.mp hy
    by_cases hn : v ∈ Y
    · exact mem_union_left _ (mem_inter.mpr ⟨hv,mem_sdiff.mpr ⟨hn,hx⟩⟩)
    · exact mem_union_right _ (mem_inter.mpr ⟨hv,mem_sdiff.mpr ⟨hz,hn⟩⟩)
  refine (Nat.cast_le.mpr ((card_le_card he).trans (card_union_le _ _))).trans ?_
  rw [Nat.cast_add,add_mul]
  exact add_le_add (h B hb) (g B hb)

omit [Fintype V] in
lemma Loss.relax {X Y : Finset V} {r t : ℝ} (h : Loss X Y A r)
    (hu : W ⊆ A) (hr : r ≤ t) : Loss X Y W t :=
  fun B hb => (h B (hu hb)).trans (mul_le_mul_of_nonneg_right hr (Nat.cast_nonneg _))

abbrev Result (b : Setup V) := ∀ j : b.Time, b.Batch j → Finset V → Prop

structure Report (P : Result b) (i : b.Time) (F : b.Batch i) (X : Finset V)
    (A : Finset (Finset V)) : Prop where
  size : Watch b.d 3 A
  stable : ∀ Y, X ⊆ Y → Loss X Y A (iota b.w) → P i F Y

namespace Position

variable {l : ℕ} (a : Position b l)

noncomputable def load := used b.d b.w (10*b.C) l a.t

lemma nonnegative : 0 ≤ a.load := by
  have hp := b.transfer.pos
  have hc := b.scales.pos
  unfold load used
  exact add_nonneg (mul_nonneg (mul_nonneg (by norm_num) hc.le)
    (sum_nonneg fun j _ => (fee_pos b.scales.positive b.scales.degree j).le))
    (by positivity)

lemma total (hl : l ≤ b.ks.length) : a.load ≤ iota b.w / 4 :=
  (a.limits hl).total

end Position

structure Archive {l : ℕ} (P : Result b) (A₀ : Finset (Finset V)) (s : Position b l)
    (A : Finset (Finset V)) : Prop where
  size : ∀ X ∈ A, log b.d ^ 12 ≤ (X.card:ℝ)
  overlap : ∀ v, (A.filter fun X => v ∈ X).card ≤ (l+1)*b.d^3
  base : A₀ ⊆ A
  fixed : Loss b.X₁ s.X A₀ s.load
  reports : ∀ j ∈ prior b.ks l, ∀ Y, s.X ⊆ Y →
    Loss s.X Y A (iota b.w - s.load) → P j (s.F j) Y

namespace Archive

variable {P : Result b} {A₀ : Finset (Finset V)} {l : ℕ} {a : Position b l}

lemma init (P : Result b) (h : Watch b.d 3 A₀) :
    Archive P A₀ (Position.initial b) A₀ := by
  refine ⟨h.size,fun v => ?_,Subset.refl _,?_,?_⟩
  · simpa using h.overlap v
  · intro Y _
    simp [Position.initial,Position.load,used]
  · simp [prior]

lemma watch (h : Archive P A₀ a A) (hl : l ≤ b.ks.length) : Watch b.d 5 A := by
  have hu : b.ks.length ≤ b.q := by
    have hh := sum_le_sum (s := univ) (fun j _ =>
      (show 1 ≤ b.ks.get j from (Stage.minimum_power _).pos.trans_le (cost_lower b.schedule j)))
    rw [show ∑ j, b.ks.get j = b.ks.sum by rw [← Fin.sum_ofFn,List.ofFn_get]] at hh
    simpa using hh.trans (show b.ks.sum ≤ b.q by have := b.schedule.sum; omega)
  have he := b.identity
  have hp : l + 1 ≤ b.d := by omega
  refine ⟨h.size,fun v => (h.overlap v).trans ?_⟩
  exact (Nat.mul_le_mul_right _ hp).trans (by
    rw [← pow_succ']
    exact Nat.pow_le_pow_right (by omega) (by decide))

lemma stable (h : Archive P A₀ a A) (hl : l ≤ b.ks.length)
    {Y : Finset V} (hs : a.X ⊆ Y) (hx : Loss a.X Y A (iota b.w / 2)) :
    ∀ j ∈ prior b.ks l, P j (a.F j) Y := by
  intro j hj
  exact h.reports j hj Y hs (hx.relax (Subset.refl _)
    (by linarith only [a.total hl,b.scales.iota_pos]))

lemma advance {z : Moves c W} {J : b.BodyID → b.Batch i} (hj : Joins z J)
    (h : Archive P A₀ s A) {B : Finset (Finset V)} (hr : Report P i (filled c.F J) z.X B) :
    Archive P A₀ hj.next (A ∪ B) := by
  have hh : Loss s.X hj.next.X A (hj.next.load - s.load) := fun _ hy => z.increment hy
  have hx : s.X ⊆ hj.next.X := c.split.grows.trans subset_union_left
  refine ⟨?_,?_, h.base.trans subset_union_left, ?_, ?_⟩
  · intro Y hy
    exact (mem_union.mp hy).elim (h.size Y) (hr.size.size Y)
  · intro v
    rw [filter_union]
    refine (card_union_le _ _).trans ((Nat.add_le_add (h.overlap v)
      (hr.size.overlap v)).trans ?_)
    rw [Nat.add_mul (i.val+1) 1,one_mul]
  · have hh' := h.fixed.follow (hh.relax h.base le_rfl)
    exact hh'.relax (Subset.refl _) (by linarith)
  · intro j hj' Y hy he
    rw [prior_step] at hj'
    rcases mem_insert.mp hj' with hji|hj'
    · subst j
      change P i (Function.update s.F i (filled c.F J) i) Y
      rw [Function.update_self]
      exact hr.stable Y hy (he.relax subset_union_right (sub_le_self _ hj.next.nonnegative))
    · have hne : j ≠ i := by
        intro he; subst j
        exact (Nat.lt_irrefl _) (mem_filter.mp hj').2
      change P j (Function.update s.F i (filled c.F J) j) Y
      rw [Function.update_of_ne hne]
      refine h.reports j hj' Y (hx.trans hy) ?_
      exact (hh.follow (he.relax subset_union_left le_rfl)).relax (Subset.refl _)
        (by linarith)

end Archive
end LinearArboricity.Payment
