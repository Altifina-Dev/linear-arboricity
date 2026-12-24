import LinearArboricity.PaymentStage

/-! Running exposure ledger for all protected measures. The transfer
counter and the payment counter need not advance at the same time. -/

open Finset SimpleGraph Real
open scoped Classical

namespace LinearArboricity.Payment
open Body Scale Waiting

universe u

variable {V : Type u} [Fintype V] {I : Type*} [Fintype I] {d k r i t : ℕ} {w K D : ℝ}
    {M G J H : SimpleGraph V} {X Y S : Finset V} {U : Finset (Finset V)}
    {A : Type*} [Fintype A] {μ : A → V → ℝ} {N : A → ℝ}

noncomputable def used (d : ℕ) (w K : ℝ) (i t : ℕ) :=
  8192 * K * (∑ j ∈ range i, fee d w j) + t * (2 / log d ^ 3)

structure History (d : ℕ) (w K : ℝ) (μ : A → V → ℝ) (N : A → ℝ)
    (X Y : Finset V) (i t : ℕ) : Prop where
  old : X ⊆ Y
  cost : ∀ a, ∑ v ∈ Y \ X, μ a v ≤ used d w K i t * N a

namespace History

section
omit [Fintype V] [Fintype A]

lemma init (d : ℕ) (w K : ℝ) (μ : A → V → ℝ) (N : A → ℝ) (X : Finset V) :
    History d w K μ N X X 0 0 := by
  exact ⟨fun _ h => h,fun _ => by simp [used]⟩

lemma grow {f : V → ℝ} (hf : ∀ v, 0 ≤ f v) (X Y S : Finset V) :
    ∑ v ∈ (Y ∪ S) \ X, f v ≤ (∑ v ∈ Y \ X, f v) + ∑ v ∈ S, f v := by
  have he : (Y ∪ S) \ X ⊆ (Y \ X) ∪ S := by
    intro v hv
    obtain ⟨hv,hn⟩ := mem_sdiff.mp hv
    exact mem_union.mpr ((mem_union.mp hv).imp_left fun hu => mem_sdiff.mpr ⟨hu,hn⟩)
  refine (sum_le_sum_of_subset_of_nonneg he (fun v _ _ => hf v)).trans ?_
  exact (le_add_of_nonneg_right (sum_nonneg (s := (Y \ X) ∩ S)
    (fun v _ => hf v))).trans_eq sum_union_inter

end

variable (h : History d w K μ N X Y i t)
include h

lemma transfer {l : ℕ} (hm : Protect.Measures μ N l d)
    (he : ∀ a, ∑ v ∈ S, μ a v ≤ 2 / log d ^ 3 * N a) :
    History d w K μ N X (Y ∪ S) i (t+1) := by
  refine ⟨h.old.trans subset_union_left,fun a => ?_⟩
  refine (grow (fun v => (hm.range a v).1) X Y S).trans
    ((add_le_add (h.cost a) (he a)).trans_eq ?_)
  unfold used
  rw [Nat.cast_add,Nat.cast_one]
  ring

lemma payment {l : ℕ} (hm : Protect.Measures μ N l d)
    (he : ∀ a, ∑ v ∈ S, μ a v ≤ 8192 * (K * fee d w i) * N a) :
    History d w K μ N X (Y ∪ S) (i+1) t := by
  refine ⟨h.old.trans subset_union_left,fun a => ?_⟩
  refine (grow (fun v => (hm.range a v).1) X Y S).trans
    ((add_le_add (h.cost a) (he a)).trans_eq ?_)
  unfold used
  rw [sum_range_succ]
  ring

lemma paid {l : ℕ} (hm : Protect.Measures μ N l d)
    {q b : ℝ} {T : I → Task V k} {p : ∀ j, Plan (T j)} {x : Job p → V × V}
    (a : Paid T d r q b (fee d w i) K (iota w) G H M Y μ N U p x) :
    History d w K μ N X (Y ∪ Job.blocked M x) (i+1) t :=
  h.payment hm a.protection

end History

structure Limits (d : ℕ) (w K D : ℝ) (i t : ℕ) : Prop where
  scales : Scales d w K
  stages : (i:ℝ) ≤ 4 * log d
  rounds : (t:ℝ) ≤ D * log d ^ 2
  small : 8*(2*D) ≤ log d ^ ((1:ℝ)/4)

namespace Limits
variable (h : Limits d w K D i t)
include h

lemma strong : used d w K i t ≤ iota w / (4 * sep w i) := by
  have hp := (h.scales.base i).positive_log
  have hs := (h.scales.base i).positive_cost
  have he : (t:ℝ) * (2 / log d ^ 3) ≤ 2*D / log d :=
    (mul_le_mul_of_nonneg_right h.rounds (by positivity : 0 ≤ 2 / log d ^ 3)).trans_eq
      (by field_simp)
  have ht := he.trans (h.scales.transfer h.small i)
  unfold used
  refine (add_le_add (h.scales.sharp h.stages) ht).trans_eq ?_
  field_simp
  ring

lemma total : used d w K i t ≤ iota w / 4 :=
  h.strong.trans (div_le_div_of_nonneg_left h.scales.iota_pos.le (by norm_num)
    (le_mul_of_one_le_right (by norm_num) (h.scales.base i).cost))

end Limits

namespace History

omit [Fintype V] [Fintype A]

variable (h : History d w K μ N X Y i t) (b : Limits d w K D i t)
include h b

lemma total (a : A) (hn : 0 ≤ N a) : ∑ v ∈ Y \ X, μ a v ≤ iota w / 4 * N a :=
  (h.cost a).trans (mul_le_mul_of_nonneg_right b.total hn)

lemma sharp (a : A) (hn : 0 ≤ N a) :
    ∑ v ∈ Y \ X, μ a v ≤ iota w / (4 * sep w i) * N a :=
  (h.cost a).trans (mul_le_mul_of_nonneg_right b.strong hn)

lemma measured (a : A) (hn : 0 ≤ N a) :
    ∑ v ∈ Y, μ a v ≤ (∑ v ∈ X, μ a v) + iota w / (4 * sep w i) * N a := by
  have hx := sum_sdiff h.old (f := μ a)
  linarith only [hx,h.sharp b a hn]

end History
end LinearArboricity.Payment
