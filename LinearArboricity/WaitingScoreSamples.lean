import LinearArboricity.WaitingScoreBody
import LinearArboricity.CutTransferExitReady

/-! A sample at cost two is a set of activated vertices, together
with the tags of the family at those vertices. Its signed score is
bounded by the size of one half of the four positions. -/

open Real Finset SimpleGraph
open scoped Classical

namespace LinearArboricity.Terminal.Project
open Payment Fragments Links Scale Body Scores Outlet

universe u

variable {V J W A U : Type u} [Fintype W] [Fintype J] [Fintype V] [Fintype A]
    {I : Type*} [Fintype I] {tags : J → W → V → Finset I}
    {D : Input (W × V) I U} {T : Finset (W × V)}
    {p : W × V → W × V → Bool} {F : SimpleGraph (W × V)}
    {k d K : ℕ} {j : J} {task : J → Task V k}
    {B : A → ↥T → Finset I} {sample : A → Finset ↥T}
    {U₀ : A → Finset J}

noncomputable def points (D : Input (W × V) I U) (B : A → ↥T → Finset I) (a : A) (x : ↥T) :=
  ∑ e ∈ B a x, pointsAt D e

lemma Input.mem_used_of {X : Type*} (D : Input X I U) {T : Finset X} {x : X × Bool} {i : I}
    (h : site T (D.place i) = x) : i ∈ D.used T x :=
  mem_filter.mpr ⟨mem_univ _,h⟩

omit [Fintype J] [Fintype A] in
lemma halves (h : D.FitsIn F T p) (x : ↥T) (R : Finset I)
    (hr : ∀ i ∈ R, (D.place i).1 = x.val) :
    R.card ≤ 4 ∧ |∑ e ∈ R, pointsAt D e| ≤ 2 := by
  let P (b : Bool) := R.filter fun i => (D.place i).2 = b
  have hh (b) : (P b).card ≤ 2 := by
    have hu : P b ⊆ D.used T (x.val,b) := by
      intro i hi
      obtain ⟨hi,hb⟩ := mem_filter.mp hi
      exact D.mem_used_of (by simp [site,hr _ hi,hb,x.property])
    refine le_trans (card_le_card hu) ((Nat.le_add_left _ _).trans ((h (x.val,b)).trans ?_))
    simp [slots,x.property]
  have hc : (P true).card + (P false).card = R.card := by
    simp only [P,card_filter,← sum_add_distrib]
    refine Eq.trans (sum_congr rfl (g := fun _ => 1) ?_) (by simp)
    intro e _
    cases he : (D.place e).2 <;> simp
  have he : ∑ e ∈ R, pointsAt D e = ((P true).card:ℝ) - (P false).card := by
    simp only [P,card_filter,Nat.cast_sum,← sum_sub_distrib]
    refine sum_congr rfl fun e _ => ?_
    cases he : (D.place e).2 <;> norm_num [pointsAt,he]
  refine ⟨by have := hh true; have := hh false; omega,?_⟩
  rw [he,abs_le]
  have ht : ((P true).card:ℝ) ≤ 2 := by exact_mod_cast hh true
  have hf : ((P false).card:ℝ) ≤ 2 := by exact_mod_cast hh false
  exact ⟨by linarith only [hf,Nat.cast_nonneg (α := ℝ) (P true).card],
    by linarith only [ht,Nat.cast_nonneg (α := ℝ) (P false).card]⟩

structure Samples (D : Input (W × V) I U) (tags : J → W → V → Finset I)
    (sample : A → Finset ↥T) (B : A → ↥T → Finset I) (U₀ : A → Finset J) (d : ℕ) : Prop where
  place : ∀ a, ∀ x ∈ sample a, ∀ e ∈ B a x, (D.place e).1 = x.val
  score : ∀ a, (d:ℝ)/L2 d^126 ≤ ∑ x ∈ sample a, points D B a x
  size : ∀ a, ((sample a).card:ℝ) ≤ 2*L2 d^12*d
  column : ∀ e, Project.column sample e ≤ exp (unit d)
  support : ∀ a, ∀ x ∈ sample a, ∀ e ∈ B a x, ∃ j ∈ U₀ a, e ∈ Fragments.tagsAt tags j
  family : ∀ a, ((U₀ a).card:ℝ) ≤ 2*L2 d^24
  rows : ∀ j, ((univ.filter fun a => j ∈ U₀ a).card : ℝ) ≤ exp (unit d)

lemma sample_size (hd : Transfer.Large K d) :
    4*(2*L2 d^12*d) ≤ unit d ^ 102 := by
  have hu := mul_le_mul_of_nonneg_right (degree_bound hd (by decide : 12 ≤ 1000))
    (Nat.cast_nonneg (α := ℝ) d)
  have he : unit d * d = unit d ^ 101 := by rw [← unit_eq d,pow_succ' _ 100]
  linarith only [he,hu,unit_gap hd 101 102 (by decide),pow_nonneg (unit_pos hd).le 101]

noncomputable def Samples.keep (h : Samples D tags sample B U₀ d) (hd : Transfer.Large K d)
    (hw : Fintype.card W ≤ d) (hf : D.FitsIn F T p) :
    Margins T (points D B) sample (Prod.fst : J × W → J) (activation d) (unit d ^ 90) :=
  retain hd hw (fun i x hx => (halves hf x _ (h.place _ _ hx)).2) h.score
    (fun i => by linarith only [h.size i,sample_size hd,Nat.cast_nonneg (α := ℝ) (sample i).card])
    h.column

omit [Fintype J] in
lemma Samples.read_size (h : Samples D tags sample B U₀ d) (hd : Transfer.Large K d)
    (hf : D.FitsIn F T p) (Z : Finset (W × V)) (a : A) :
    ((Outlet.read sample Z B a).card:ℝ) ≤ unit d ^ 102 := by
  have he : (Outlet.read sample Z B a).card ≤ 4*(sample a).card := by
    refine card_biUnion_le.trans ?_
    have hu : ∑ x ∈ Outlet.kept sample Z a, (B a x).card ≤ ∑ _x ∈ Outlet.kept sample Z a, 4 :=
      sum_le_sum fun x hx => (halves hf x _ (h.place _ _ (mem_filter.mp hx).1)).1
    simp only [sum_const,smul_eq_mul] at hu
    exact hu.trans ((Nat.mul_le_mul_right _ (card_filter_le _ _)).trans_eq (mul_comm _ _))
  refine le_trans (b := 4*((sample a).card:ℝ)) (by exact_mod_cast he) ?_
  exact (mul_le_mul_of_nonneg_left (h.size a) (by norm_num)).trans (sample_size hd)

end LinearArboricity.Terminal.Project
