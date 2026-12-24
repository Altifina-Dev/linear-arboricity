import LinearArboricity.CutTransferPortsAfter

/-!
The port multiplicity and test hypotheses in the rejoining theorem
follow from the actual matching and the split tests at the vertices.
-/

open Finset SimpleGraph Real
open scoped Classical

namespace LinearArboricity.Cycles.StageRanks

open Cut Cut.Draw Body LinearArboricity.Scale Payment Nibble Ranks

attribute [local instance 2500] pointDec rankDec

universe u

variable {k : ℕ} {V : Type u} [Fintype V] {I Y : Type u} [Fintype Y]
    {M : SimpleGraph V} {R : I → Fin k → Y → Finset V}
    {T : I → Payment.Task Y k} {i : I} {u v : Y} {c : Fin k} {x : V}
    {d n : ℕ} {q t : ℝ} {a : Fin n → I} {l r : Fin n → Y}

variable {f : V → Bool} {P : Finset (Link V n)}

open Cut.Join

lemma StageSize.mark_slack (s : StageSize d k q) :
    4*q/height d ≤ tau d^2 * k / 2 := by
  have hp := s.pos
  have h₃ : 0 < L3 d := by linarith only [s.three]
  have ho : 1 ≤ L3 d := by linarith only [s.three]
  have hc : 32 * L3 d ^ 16 ≤ height d := by
    refine le_trans (mul_le_mul_of_nonneg_right
      ((by norm_num : (32:ℝ) ≤ 2^5).trans (pow_le_pow_left₀ (by norm_num) s.three _))
      (by positivity)) ?_
    rw [← pow_add]
    exact (pow_le_pow_right₀ ho (by decide : 5 + 16 ≤ 25)).trans s.high_enough
  refine le_trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left s.high (by norm_num : (0:ℝ) ≤ 4)) hp.le) ?_
  unfold tau
  have hk := s.positive
  field_simp
  linarith only [hc]

lemma StageMatching.all_vertex (h : StageMatching T M R d q t a l r f P)
    (b : Post T M R d q t) (s : StageSize d k q) (i : I) (v : Y) :
    ∑ c, (((leftOver P (R i c v)).card : ℝ) - mark (R i c) f v) ≤ 4*q/height d := by
  by_cases hv : v ∈ verts (T i).J
  · exact h.vertex b i ⟨v,hv⟩
  have he (c) : R i c v = ∅ :=
    not_nonempty_iff_eq_empty.mp (mt (b.support_location i c v) hv)
  have hq := s.positive.trans_le s.low
  have hp := s.pos
  simp only [Cut.Draw.mark,leftOver,he,filter_empty,card_empty,Nat.cast_zero,sub_zero,sum_const_zero]
  positivity

lemma StageMatching.all_neighbor (h : StageMatching T M R d q t a l r f P)
    (b : Post T M R d q t) (s : StageSize d k q) (i : I) (c : Fin k) (v : Y) :
    ∑ u ∈ (T i).Q.neighborFinset v, (((leftOver P (R i c u)).card : ℝ) - mark (R i c) f u) ≤
      4*q/height d := by
  by_cases hv : v ∈ verts (T i).J
  · exact h.neighbor b i c ⟨v,hv⟩
  have he : (T i).Q.neighborFinset v = ∅ :=
    eq_empty_iff_forall_notMem.mpr fun u hu ↦ hv
      (mem_verts.mpr ⟨u,(b.data i).pool ((mem_neighborFinset _ _ _).mp hu)⟩)
  have hq := s.positive.trans_le s.low
  have hp := s.pos
  rw [he,sum_empty]
  positivity

def SplitTests (T : I → Payment.Task Y k) (d : ℕ) (D t : ℝ) :=
  ∀ i c A B, (A = (T i).A ∧ B = (T i).B) ∨ (A = (T i).B ∧ B = (T i).A) →
    Branch (array (T i).Q A B (share d (T i).J) t) (L3 d^9) t (testRange (T i).J d t)
      (fun v ↦ share d (T i).J v) (fun v ↦ ((T i).tag c v : ℝ)/2) (4/D)

variable [Fintype I] {D : ℝ} {p : ∀ i, Plan (T i)} {y : Job p → Y × Y}

lemma StageMatching.outcomes (h : StageMatching T M R d q t a l r f P)
    (b : Post T M R d q t) (s : StageSize d k q) (ht : q ≤ 4*t)
    (w : SplitTests T d D t) (cnt : ∀ i c v, (R i c v).card = Job.tokens p y i c v) :
    Chosen.Outcomes p y d D t (height d) (labelOf P R) (siteOf P R) (sideOf T P R) R f := by
  refine ⟨b.located P,cnt,fun i c v u z hv hu ↦ (b.unique _ _ _ _ _ _ _ hv hu).2.2,?_,?_,?_,
    h.together,fun i c A B ha ↦ ⟨w i c A B ha,h.test i c A B ha⟩⟩
  · intro i c v
    rw [copies_eq]
    exact sub_nonneg.mp ((Nat.cast_nonneg _).trans (h.more_count (R i c v)).ge)
  · intro i c v
    simp only [copies_eq]
    exact (h.all_neighbor b s i c v).trans
      (div_le_div_of_nonneg_right (by linarith only [ht]) s.pos.le)
  · intro i v
    simp only [copies_eq]
    exact (h.all_vertex b s i v).trans s.mark_slack

end LinearArboricity.Cycles.StageRanks
