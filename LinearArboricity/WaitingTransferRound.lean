import LinearArboricity.WaitingTransferReceiver

/-! Complete transfer round and total loss over an arbitrary family of
rounds, whenever the indicated measure is protected during those rounds. -/

open Finset SimpleGraph Real
open scoped Classical

namespace LinearArboricity.Transfer
open Protect

universe u

variable {V : Type u} [Fintype V] {I J : Type*} [Fintype I] [Fintype J]
    {G M H : SimpleGraph V} {d K : ℕ} {P : Finset (Sym2 V)}
    {ψ : I → ↥P → ℝ} {μ : J → V → ℝ} {R : J → ℝ} {X : Finset V}

theorem exists_transfer (hd : Large K d) (r : Receiver G H M X)
    (h : Eligible G M P d) (ht : Tests P ψ d) (hm : Measures μ R K d) :
    ∃ T B, Intervals μ d K T ∧ Round G M P ψ T d B ∧
      Receiver G (enlarge H M B) (remain M B) (X ∪ blocked M B) ∧
      Disjoint X (blocked M B) ∧
      (∀ j, ∑ v ∈ blocked M B, μ j v ≤ 2 / log d ^ 3 * R j) ∧
      (∀ i, ∃ e ∈ B, 0 < ψ i e) := by
  obtain ⟨T, t⟩ := hm.intervals hd
  obtain ⟨B, b⟩ := separate hd h ht t
  refine ⟨T, B, t, b, b.receive h r,
    disjoint_left.mpr (fun x hx hy => (r.clear x).mp (h.clean_blocked hy) hx),
    fun j => t.transfer hm hd j _ b.upper, ?_⟩
  intro i
  by_contra! hle
  have hh : ∑ e ∈ B, ψ i e ≤ 0 := sum_nonpos hle
  have hs : 0 < scale d := hd.cover.pos.trans_le hd.d_le
  exact (not_lt.mpr hh) (lt_of_lt_of_le (by positivity) (b.lower i))

variable {L : Type*} {w : V → ℝ} {A : ℝ} {F : L → Finset V} {S : Finset L}

omit [Fintype V] in
lemma union_loss (hw : ∀ v, 0 ≤ w v) (h : ∀ i ∈ S, ∑ v ∈ F i, w v ≤ A) :
    ∑ v ∈ S.biUnion F, w v ≤ S.card * A := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    rw [biUnion_insert, card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    have he : (∑ v ∈ F i ∪ S.biUnion F, w v) + ∑ v ∈ F i ∩ S.biUnion F, w v =
        (∑ v ∈ F i, w v) + ∑ v ∈ S.biUnion F, w v := sum_union_inter
    have hh : 0 ≤ ∑ v ∈ F i ∩ S.biUnion F, w v := sum_nonneg fun v _ => hw v
    linarith only [he, hh, h i (mem_insert_self _ _), ih (fun j hj => h j (mem_insert_of_mem hj))]

omit [Fintype V] in
lemma total_loss (hd : Large K d) (hw : ∀ v, 0 ≤ w v) (ha : 0 ≤ A) {C : ℝ}
    (hn : (S.card : ℝ) ≤ C * log d ^ 2)
    (h : ∀ i ∈ S, ∑ v ∈ F i, w v ≤ 2 / log d ^ 3 * A) :
    ∑ v ∈ S.biUnion F, w v ≤ 2 * C / log d * A := by
  have hp := hd.pos
  refine (union_loss hw h).trans ((mul_le_mul_of_nonneg_right hn (by positivity)).trans ?_)
  exact le_of_eq (by field_simp)

end LinearArboricity.Transfer
