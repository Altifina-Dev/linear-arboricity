import LinearArboricity.CutTransferEndWeight
import LinearArboricity.CutTransferPayments

/-!
Applying the two exclusions in §11.2.1 to the actual free graphs after
the payments. The first deletes at most Λ₄ edges at each vertex and
the second at most 2√Λ₄ edges.
-/

open Finset SimpleGraph Real
open scoped Classical

namespace LinearArboricity.Cycles.StageRanks

open Body LinearArboricity.Scale Payment Payment.Job Nibble Ranks

attribute [local instance 2500] pointDec rankDec

universe u

variable {k : ℕ} {V : Type u} [Fintype V] {I Y : Type*} [Fintype I] [Fintype Y]
    {M : SimpleGraph V} {R : I → Fin k → Y → Finset V}
    {T : I → Payment.Task Y k} {i : I} {u v : Y}
    {d z : ℕ} {q t ε K ι : ℝ} {D : SimpleGraph Y} {X : Finset Y}
    {U : Finset (Finset Y)} {p : ∀ i, Plan (T i)} {x : Job p → Y × Y}

noncomputable def propShare (T : I → Payment.Task Y k) (d : ℕ) (i : I) := share d (T i).J

def agrees (T : I → Payment.Task Y k) (R : I → Fin k → Y → Finset V) (d : ℕ)
    (i : I) (u v : Y) :=
  |joint R i u v / 4 - k * propShare T d i u * propShare T d i v| ≤ 2 * k / √(L4 d)

omit [Fintype V] [Fintype I] in
lemma agrees_swap (ha : agrees T R d i u v) : agrees T R d i v u := by
  have he : joint R i v u = joint R i u v := sum_congr rfl fun _ _ ↦ mul_comm _ _
  rw [agrees,he,mul_right_comm (k:ℝ)]
  exact ha

omit [Fintype V] [Fintype Y] [Fintype I] in
lemma clashes_swap (M : SimpleGraph V) (R : I → Fin k → Y → Finset V) (i : I) (u v : Y) :
    clashes M R i u v = clashes M R i v u := by
  ext c
  simp only [clashes,mem_filter,mem_univ,true_and]
  exact ⟨fun ⟨x,hx,y,hy,he⟩ ↦ ⟨y,hy,x,hx,he.symm⟩,
    fun ⟨x,hx,y,hy,he⟩ ↦ ⟨y,hy,x,hx,he.symm⟩⟩

noncomputable def eligible (T : I → Payment.Task Y k) (M : SimpleGraph V)
    (R : I → Fin k → Y → Finset V) (d : ℕ) (i : I) : SimpleGraph Y where
  Adj u v := (T i).R.Adj u v ∧ agrees T R d i u v ∧
    ((clashes M R i u v).card : ℝ) ≤ k / √(L4 d)
  symm _ _ h := ⟨h.1.symm,agrees_swap h.2.1,by rw [clashes_swap]; exact h.2.2⟩
  loopless _ h := h.1.ne rfl

omit [Fintype V] [Fintype I] in
lemma free_le (T : I → Payment.Task Y k) (M : SimpleGraph V)
    (R : I → Fin k → Y → Finset V) (d : ℕ) (i : I) :
    eligible T M R d i ≤ (T i).R := fun _ _ h ↦ h.1

structure Post (T : I → Payment.Task Y k) (M : SimpleGraph V) (R : I → Fin k → Y → Finset V)
    (d : ℕ) (q t : ℝ) : Prop extends Sites M R where
  large : Pool.Large d
  data : ∀ i, (T i).Shape d
  support_location : ∀ i c v, (R i c v).Nonempty → v ∈ verts (T i).J
  pair_error : ∀ i u, ∃ B : Finset Y, (B.card : ℝ) ≤ L4 d ∧
    ∀ v, (T i).J.Adj u v → v ∉ B → agrees T R d i u v
  scalar : ∀ i c Y s, (T i).Region q t Y s → ∀ g, (T i).Coefficient d g →
    |∑ v ∈ Y, g v * ((R i c v).card / (2:ℝ) - propShare T d i v)| ≤ L4 d ^ (-(2:ℝ)/3) * s
  waiting : ∀ i v, |((T i).R.degree v : ℝ) - 2 * (1 - tau d) * k * propShare T d i v| ≤
    2 * L4 d ^ (-(3:ℝ)/4) * q

theorem post (b : Sites M R) (h : Chosen T d z q t ε K ι X D U p x)
    (hc : ∀ i c v, (R i c v).card = tokens p x i c v)
    (he : ∀ i v, |((T i).R.degree v : ℝ) - 2 * (1 - tau d) * k * share d (T i).J v| ≤
      2 * L4 d ^ (-(3:ℝ)/4) * q)
    (hs : ∀ i c v, 0 < (T i).tag c v → v ∈ verts (T i).J) : Post T M R d q t := by
  refine ⟨b,h.inputs.large,fun i ↦ (h.inputs.data i).toShape,?_,?_,?_,he⟩
  · intro i c v hv
    have hh := card_pos.mpr hv
    rw [hc] at hh
    exact hs i c v (hh.trans_le (h.available i c v).1)
  · intro i u
    obtain ⟨B,h₁,h₂⟩ := h.together i u
    refine ⟨B,h₁,fun v hv hB ↦ ?_⟩
    simpa only [tokenJoint,agrees,joint,hc,propShare] using h₂ v hv hB
  · intro i c Y s hy g hg
    simpa only [hc,propShare] using h.token_scalar hy hg c

omit [Fintype I] in
lemma Post.removed (b : Post T M R d q t) [NeZero k] (i : I) (u : Y) :
    (((T i).R.neighborFinset u \ (eligible T M R d i).neighborFinset u).card : ℝ) ≤
      L4 d + 2 * √(L4 d) := by
  obtain ⟨B,h₁,h₂⟩ := b.pair_error i u
  have hs : (T i).R.neighborFinset u \ (eligible T M R d i).neighborFinset u ⊆
      B ∪ crowded M R (√(L4 d)) i u := by
    intro v hv
    obtain ⟨hl,hr⟩ := mem_sdiff.mp hv
    rw [mem_neighborFinset] at hl hr
    by_cases h : v ∈ B
    · exact mem_union_left _ h
    · refine mem_union_right _ (mem_filter.mpr ⟨mem_univ _,?_⟩)
      rw [Fintype.card_fin]
      exact lt_of_not_ge fun hh ↦ hr ⟨hl,h₂ v ((b.data i).free hl) h,hh⟩
  refine le_trans (Nat.cast_le.mpr ((card_le_card hs).trans (card_union_le _ _))) ?_
  rw [Nat.cast_add]
  exact add_le_add h₁ (b.crowded_bound (Real.sqrt_pos.mpr b.large.pos) i u)

omit [Fintype I] in
lemma Post.label_error (b : Post T M R d q t) (ha : (eligible T M R d i).Adj u v) :
    |((pairs M R i u v).edgeFinset.card : ℝ) -
        4 * k * propShare T d i u * propShare T d i v| ≤ 12 * k / √(L4 d) := by
  have h₁ := b.count_label ha.ne i
  have h₂ := ha.2.1
  unfold agrees at h₂
  rw [mul_div_assoc] at h₂ ⊢
  rw [abs_le] at h₁ h₂ ⊢
  constructor <;> linarith only [h₁.1,h₁.2,h₂.1,h₂.2,ha.2.2]

end LinearArboricity.Cycles.StageRanks
