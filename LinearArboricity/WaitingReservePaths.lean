import LinearArboricity.WaitingReserveMargin

/-! Simultaneous random activation and prescription tests at the
actual scales. The path events run over one finite list of walks. -/

open Real Finset SimpleGraph
open scoped Classical

namespace LinearArboricity.Terminal.SparsePaths
open Payment Fragments Links Scale Body Scores Sequence Project

universe u

variable {V A : Type u} [Fintype V] [Fintype A] {G : SimpleGraph V}
    {d n m K : ℕ} {S : A → Finset V} {s : A → V → ℝ} {a : A → ℝ}
    {D : Type*} [Fintype D] [Nonempty D]

noncomputable def activated (y : V → Bool × D) :=
  univ.filter fun v => (y v).1

omit [Fintype D] [Nonempty D] in
lemma sparse {l : ℕ} (y : V → Bool × D)
    (h : ∀ i : Segment G (8*l), active (rep i).inside y ≤ 3*l) :
    Free.Slots.Sparse G (activated y) l := by
  intro P hp
  let i : Segment G (8*l) := ⟨encode (8*l) P,P,hp,rfl⟩
  have hh : (rep i).len = 8*l := rep_bad i
  obtain ⟨hl,he⟩ := encode_injective hh.le hp.le (show encode (8*l) (rep i) = encode (8*l) P
    from rep_encode i)
  have ht : (rep i).inside = P.inside := by
    simp only [Sequence.inside,← hl]
    exact image_congr (fun j hj => he _ (mem_Ioo.mp hj).2.le)
  have hu := h i
  rw [active,Transfer.hits,ht] at hu
  have hx : P.inside ∩ activated y = P.inside.filter fun v => (y v).1 := by
    ext x; simp [activated]
  rw [hx]
  exact_mod_cast hu

omit [Fintype V] in
lemma size (i : Segment G n) : (rep i).inside.card ≤ n := by
  have he : (rep i).len = n := rep_bad i
  refine card_image_le.trans ?_
  rw [Nat.card_Ioo,he]
  omega

lemma activate (h : Pool.Large d) (hd : Transfer.Large K d)
    (hm : 0 < m) (hm' : (m:ℝ) ≤ L2 d) (hg : ∀ v, G.degree v ≤ m)
    (hs : ∀ i, ∀ v ∈ S i, 0 ≤ s i v ∧ s i v ≤ m)
    (hr : ∀ i, ((S i).card:ℝ) ≤ 2*L2 d^12*d)
    (hc : ∀ v, Project.column S v ≤ exp (Scores.unit d))
    (z : A → V → D)
    (hx : ∀ i, demand d ≤ activation d / Fintype.card D * (∑ v ∈ S i, s i v) - a i) :
    ∃ y : V → Bool × D, (∀ i, a i ≤ sample (S i) (s i) (z i) y) ∧
      Free.Slots.Sparse G (activated y) (window d) := by
  have hp := unit_pos hd
  have he := (degree_bound hd (by decide : 1 ≤ 1000))
  rw [pow_one] at he
  have hu : (m:ℝ)^2 ≤ Scores.unit d ^ 3 :=
    (pow_le_pow_left₀ (Nat.cast_nonneg _) (hm'.trans he) _).trans
      (pow_le_pow_right₀ (unit_one hd) (by decide))
  have row i := Scores.small hd (Nat.cast_nonneg (α := ℝ) (S i).card)
    (by linarith only [hr i,sample_size hd,Nat.cast_nonneg (α := ℝ) (S i).card])
    hu ((demand_lower h hd).trans (hx i))
  have ht := width_pos h hd
  obtain ⟨y,hy,hs'⟩ := divisions (P := fun i : Segment G (8*window d) => (rep i).inside)
    (t := 1/Scores.unit d^20) (H := Scores.unit d^20) (C := Fragments.allowance d)
    (u := 3*window d) (h := √(width d)) (B := a) (Q := many d)
    (activation_bound hd).1.le ((activation_bound hd).2.1.trans (by norm_num))
    (by positivity) (slope_pos h hd) hs z
    (fun i => by rw [mul_comm ((S i).card:ℝ)]; exact (row i).tail)
    (by unfold Fragments.allowance; positivity) (fun i => (row i).width) hc
    (fun i => by rw [Real.sq_sqrt ht]; exact path_tail h hd (size i))
    (fun i => by rw [Real.sq_sqrt ht]; exact path_width h hd (size i))
    (fun v => (Nat.cast_le.mpr (frequency hm hg v _)).trans (many_lower h hd hm hm'))
    (by
      rw [Real.sq_sqrt ht]
      linarith only [activation_cost hd,path_cost h hd,exp_pos (-(Scores.unit d ^ 20)/4)])
  exact ⟨y,hy,sparse y hs'⟩

end LinearArboricity.Terminal.SparsePaths
