import LinearArboricity.CutTransferMarkEvents

/-!
The mark tests for the two sides and all pool edges obey the local
lemma bounds, including the total weight charged to any one token.
-/

open Finset SimpleGraph Real
open scoped Classical

namespace LinearArboricity.Cycles.StageRanks

open Cut Cut.Draw Body LinearArboricity.Scale Payment Nibble Ranks

attribute [local instance 2500] pointDec rankDec

universe u

variable {k : ℕ} {V : Type u} [Fintype V] {I Y : Type*} [Fintype Y]
    {M : SimpleGraph V} {R : I → Fin k → Y → Finset V}
    {T : I → Payment.Task Y k} {i : I} {u v : Y} {c : Fin k} {x : V}
    {d n : ℕ} {q t : ℝ} {a : Fin n → I} {l r : Fin n → Y}

lemma StageSize.scope_bound (s : StageSize d k q) :
    (4:ℝ) * n0 d ≤ width d ∧ 2 * (n0 d:ℝ)^3 ≤ width d := by
  have hn := s.large.bounds.large
  have ho : (1:ℝ) ≤ n0 d := by linarith only [hn]
  have hh : (4:ℝ) ≤ (n0 d:ℝ)^3 := by
    exact le_trans (by linarith only [hn]) (le_self_pow₀ ho (by decide : 3 ≠ 0))
  rw [width,show 6=3+3 by rfl,pow_add]
  exact ⟨mul_le_mul hh (le_self_pow₀ ho (by decide : 3 ≠ 0)) (Nat.cast_nonneg _)
      (by positivity),
    mul_le_mul_of_nonneg_right (by linarith only [hh]) (by positivity)⟩

lemma Post.checked [Fintype I] (b : Post T M R d q t) (s : StageSize d k q)
    (g : Growth 60000000 d)
    (w : ∀ i, PoolStart (T i).J (T i).Q (T i).A (T i).B d t) :
    Checked (events T R d t) (tau d) (width d) ((n0 d:ℝ)^3 * togetherCost d) := by
  have h₀ : 0 ≤ togetherCost d := by unfold togetherCost; positivity
  have h₁ : 4 ≤ tau d^4 * k :=
    le_trans (le_trans (by norm_num : (4:ℝ) ≤ 2^9)
      (pow_le_pow_left₀ (by norm_num) s.three _)) s.together_bound
  have h₂ (i : I) (c : Fin k) (A B : Finset Y) (ha : A ⊆ verts (T i).J) :
      ((onSide (T i) (R i c) d t A B).scope.card : ℝ) ≤ width d := by
    refine le_trans (Nat.cast_le.mpr ((b.cells i c A).checkSize
      (array (T i).Q A B (share d (T i).J) t) d t _)) (le_trans ?_ s.scope_bound.1)
    rw [Fintype.card_coe,Nat.cast_mul,Nat.cast_ofNat,mul_comm]
    exact mul_le_mul (by norm_num) (Nat.cast_le.mpr ((card_le_card ha).trans
      (b.data i).expander.size)) (Nat.cast_nonneg _) (by norm_num)
  refine Checked.uniform ?_ ?_ (b.event_col s) h₀ ?_
  · rintro ⟨i,⟨c,_|_⟩|z⟩
    · have he := (w i).dual
      rw [array_swap] at he
      exact (b.cells i c (T i).B).checked he g _
    · exact (b.cells i c (T i).A).checked (w i).bounds g _
    · exact (b.near i z.property.ne).checked b.large.tau.1 b.large.tau.2 (by simp) h₁
  · rintro ⟨i,⟨c,_|_⟩|z⟩
    · exact h₂ i c _ _ (b.data i).right_sub
    · exact h₂ i c _ _ (b.data i).left_sub
    · refine le_trans (Nat.cast_le.mpr (b.near i z.property.ne).card) (le_trans ?_ s.scope_bound.1)
      rw [Fintype.card_fin,Nat.cast_mul,Nat.cast_ofNat,mul_comm]
      exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (s.small.trans s.large.dom)) (by norm_num)
  · rintro ⟨i,⟨c,_|_⟩|z⟩
    · exact le_rfl
    · exact le_rfl
    · exact mul_le_mul (by norm_num) (Real.exp_le_exp.mpr (neg_le_neg s.together_bound))
        (Real.exp_pos _).le (by norm_num)

structure MarkedInputs (T : I → Payment.Task Y k) (R : I → Fin k → Y → Finset V)
    (d : ℕ) (t : ℝ) (f : V → Bool) : Prop where
  together : Together R f (fun i ↦ (T i).Q) d k
  test : ∀ i c A B, (A = (T i).A ∧ B = (T i).B) ∨ (A = (T i).B ∧ B = (T i).A) →
    Passed (fun v : A ↦ R i c v) (array (T i).Q A B (share d (T i).J) t)
      (L3 d^9) t (tau d) (2*tau d) (testRange (T i).J d t) f

lemma Post.read (b : Post T M R d q t) {f : V → Bool}
    (h : ∀ z, (events T R d t z).good f) : MarkedInputs T R d t f := by
  refine ⟨fun i u v he ↦ ?_,?_⟩
  · have hh := (b.data i).pool he
    let x : ↥(verts (T i).J) := ⟨u,mem_verts.mpr ⟨v,hh⟩⟩
    let y : ↥(verts (T i).J) := ⟨v,mem_verts.mpr ⟨u,hh.symm⟩⟩
    exact h ⟨i,.inr ⟨(x,y),he⟩⟩
  · rintro i c A B (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
    · exact h ⟨i,.inl (c,true)⟩
    · exact h ⟨i,.inl (c,false)⟩

end LinearArboricity.Cycles.StageRanks
