import LinearArboricity.CutTransferRetained

/-!
The windows furnished by the retained exits of a joined circuit are
disjoint. Their total number of physical edges has the required lower
bound, and their incidences are counted among the selected windows.
-/

open Finset SimpleGraph Real
open scoped Classical

namespace LinearArboricity.Cycles.StageRanks

open Cut Cut.Draw Cut.Join Body LinearArboricity.Scale Nibble Ranks

attribute [local instance 2500] pointDec rankDec

universe u

variable {k : ℕ} {V : Type u} [Fintype V] {I Y : Type u} [Fintype Y]
    {M : SimpleGraph V} {R : I → Fin k → Y → Finset V}
    {T : I → Payment.Task Y k} {i : I} {u v : Y} {c : Fin k} {x : V}
    {d n : ℕ} {q t : ℝ} {a : Fin n → I} {l r : Fin n → Y}
    {f : V → Bool} {P : Finset (Link V n)} {L : Sym2 V → Prop} {e : Sym2 V}
    {W : Sym2 V → Finset (Sym2 Y)}

variable [Fintype I]

omit [Fintype Y] in
lemma FixedWindows.total (a : FixedWindows M R L W d)
    {A : Finset (Sym2 V)} (he : ∀ e ∈ A, eligibleWindow M R L c e) :
    (A.biUnion W).card = A.card * Payment.window d := by
  have hd : (A : Set (Sym2 V)).PairwiseDisjoint W := by
    intro e ha g hb hn
    refine disjoint_left.mpr ?_
    intro z hz h'
    have hh : ∃ v, v ∈ z := by
      induction z using Sym2.inductionOn with
      | _ u v => exact ⟨u,by simp⟩
    obtain ⟨v,hv⟩ := hh
    exact hn (a.unique c e g (he _ ha) (he _ hb) v
      (mem_biUnion.mpr ⟨z,hz,Sym2.mem_toFinset.mpr hv⟩)
      (mem_biUnion.mpr ⟨z,h',Sym2.mem_toFinset.mpr hv⟩))
  rw [card_biUnion hd]
  exact (sum_congr rfl (fun e he' ↦ a.length c e (he _ he'))).trans (by
    rw [sum_const,smul_eq_mul])

lemma window_lower (h : Pool.Large d) :
    tau d^2*d*L2 d^260 ≤ tau d^2*d/L2 d^230/2 * Payment.window d := by
  have hh : 2 * L2 d ^ 490 ≤ Payment.window d := by
    refine le_trans (mul_le_mul_of_nonneg_right
      (show 2 ≤ L2 d by linarith only [h.regular.scale]) (by positivity)) ?_
    rw [← pow_succ']
    exact (pow_le_pow_right₀ h.regular.one (by decide : 490+1 ≤ 500)).trans (Nat.le_ceil _)
  have hp := h.regular.pos
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hh (by positivity))
  apply le_of_eq
  field_simp

variable {p z : ∀ c, Port P R c → Port P R c}
    {s : Port P R c → Bool} {Q : I → SimpleGraph Y}

namespace Joined

variable (b : Joined M P R c (p c) (z c) s)
    (h : Replacement p z (labelOf P R) (sideOf T P R) (siteOf P R) Q)

include b h

lemma windows (hm : StageMatching T M R d q t a l r f P) (hs : Pool.Large d)
    (hw : FixedWindows M R L W d)
    (hn : tau d^2*d/L2 d^230/2 ≤
      ((markedPairs (exits M R L c (participants P R c s)) f).card:ℝ)) :
    ∃ A : Finset (Sym2 V), tau d^2*d/L2 d^230/2 ≤ (A.card:ℝ) ∧
      tau d^2*d*L2 d^260 ≤ ((A.biUnion W).card:ℝ) ∧
      (∀ e ∈ A, ∀ x ∈ e, ∃ w : Port P R c, s w = true ∧ tokenOf P R c w = x) ∧
      (∀ e ∈ A, eligibleWindow M R L c e) ∧
      ∀ e ∈ A, ∀ v ∈ pathEnds (W e), e ∈ markedPairs (windowsAt M R L W v) f := by
  let A := markedPairs (exits M R L c (participants P R c s)) f
  have he (e) (ha : e ∈ A) := b.selected h hm ha
  refine ⟨A,hn,?_,fun _ ha ↦ b.contains h hm ha,he,?_⟩
  · rw [hw.total he,Nat.cast_mul]
    exact (window_lower hs).trans (mul_le_mul_of_nonneg_right hn (Nat.cast_nonneg _))
  · intro e ha v hv
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨(he e ha).1,⟨c,he e ha⟩,hv⟩,(mem_filter.mp ha).2⟩

end Joined
end LinearArboricity.Cycles.StageRanks
