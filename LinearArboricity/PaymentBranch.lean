import LinearArboricity.PaymentKernel

/-! Blocked neighbors through the coarse chain. Away from the kernel,
each level contributes at most eight units of error. The remaining
share is at most three quarters, so thirty-two suffice in total. -/

open Finset SimpleGraph Real
open scoped Classical

namespace LinearArboricity.Payment.Coarse
open Splitting Potential Scale

universe u

variable {V : Type u} [Fintype V] {d k r l u : ℕ} {m α : ℝ} {M G H L W : SimpleGraph V}
    {X U Z : Finset V} {P : Finset (SimpleGraph V)} {o : V → V → Bool}
    {T E Y S : Finset (Sym2 V)} {rank : V → ℕ} {a : V → V → ℕ}
    {x y : V} {i j b : Bool} {e : Sym2 V}
    {A : Type*} [Fintype A] {μ : A → V → ℝ} {N : A → ℝ}
    {B : Finset ↥S} {F : Bool → Finset (Sym2 V)}
    {s : ℕ} {ks : List ℕ} {R : Finset (Sym2 V)} {J : Fin ks.length → Finset (Sym2 V)}
    {L' M' : SimpleGraph V} {X' : Finset V}

def Off (H : SimpleGraph V) (T E : Finset (Sym2 V)) (d k : ℕ) (X : Finset V) :=
  ∀ x, (degIn (portion H (T \ E)) X x:ℝ) ≤ 1 / log d * k + 32

omit [Fintype A]

lemma off_child (hb : Body.Bundle W d P H) (hw : H ≤ G)
    (ht : T ⊆ edgeList W) (ho : DirectedSet T o) (hm : M ≤ G)
    (hs : Stage.Split (Stage.minimum d) k u)
    (h : RecordDivision G H L M X U T E o a d k u l m (tagCat P (flags rank) X) μ N S B F)
    (hx : Off H T E d k X) (j : Bool) :
    Off H (F j) (F j ∩ E) d (costs k u j) (X ∪ Transfer.blocked M B) := by
  intro v
  have hh := costs_bounds hs j
  have hg := mul_le_mul_of_nonneg_left (hx v)
    ((by norm_num : (0:ℝ) ≤ 1/4).trans hh.1)
  have he := outside_step hb ht ho (h.counts j) v
  have hu := h.round.neighbors h.eligible hm ((portion_sub H (F j \ (F j ∩ E))).trans hw) v
  have hv : (degIn (portion H (F j \ (F j ∩ E))) (Transfer.blocked M B) v:ℝ) ≤ 4 :=
    by exact_mod_cast hu
  rw [(cost_share hs).2.2.2 j]
  refine (Waiting.degIn_union _ _ _ _).trans ?_
  linarith only [hv,he,hg,hh.2]

lemma gain (h : Splitting.History G H U d m a o (tagCat P (flags rank)) μ N
    L M X l k ks s T E L' M' X' R J) (A : SimpleGraph V) (ha : A ≤ G) (v : V) :
    (degIn A X' v : ℝ) ≤ degIn A X v + 4 * (ks.length:ℝ) := by
  induction h with
  | stop => simp
  | @step L M X l k u ks s T E S B Y L' M' X' R J _ _ hr div _ _ ih =>
    have hm := div.round.neighbors div.eligible
      (le_sup_right.trans hr.sub) ha v
    have hu := Waiting.degIn_union A X (Transfer.blocked M B) v
    rw [List.length_cons,Nat.cast_add,Nat.cast_one]
    have hn : (degIn A (Transfer.blocked M B) v:ℝ) ≤ 4 := by exact_mod_cast hm
    linarith only [ih,hu,hn]

lemma small_errors (h : Transfer.Large r d) (hl : (l:ℝ) ≤ 4 * log d)
    {z : ℕ} (hz : log d ^ 12 ≤ z) : 32 + 4*(l:ℝ) ≤ 1 / log d * z := by
  have hp := h.pos
  have hh : 1 ≤ log d := by linarith only [h.log]
  have hw : log d ^ 3 ≤ log d ^ 12 := pow_le_pow_right₀ hh (by decide)
  rw [one_div, inv_mul_eq_div, le_div_iff₀ hp]
  linarith only [hw,hz,mul_le_mul_of_nonneg_right hl hp.le,
    mul_le_mul_of_nonneg_right hh hp.le, mul_le_mul_of_nonneg_right h.log (sq_nonneg (log d)),
    sq_nonneg (log d)]

structure Guard (H : SimpleGraph V) (U X : Finset V) (d k : ℕ) (T : Finset (Sym2 V)) : Prop where
  degree : ∀ v, (portion H T).degree v ≤ 2*k
  large : ∀ v, (portion H (T ∩ kernelSet H U)).degree v ≠ 0 →
    log d ^ 12 ≤ (portion H (T ∩ kernelSet H U)).degree v
  real : ∀ v, (degIn (portion H T) X v : ℝ) ≤ (324 * (1 / log d)) * k
  core : ∀ v, (degIn (portion H (T ∩ kernelSet H U)) X v : ℝ) ≤
    (162 * (1 / log d)) * (portion H (T ∩ kernelSet H U)).degree v

lemma partition (E : Finset (Sym2 V)) (X : Finset V) (x : V) :
    (degIn (portion H T) X x:ℝ) ≤ degIn (portion H (T \ E)) X x +
      (degIn (portion H E) X x:ℝ) := by
  rw [← Nat.cast_add]
  refine Nat.cast_le.mpr ((card_le_card ?_).trans (card_union_le _ _))
  intro y hy
  obtain ⟨hy,hz⟩ := mem_inter.mp hy
  have hh := (mem_neighborFinset _ _ _).mp hy
  by_cases hv : s(x,y) ∈ E
  · exact mem_union_right _ (mem_inter.mpr ⟨(mem_neighborFinset _ _ _).mpr ⟨hh.1,hv⟩,hz⟩)
  · exact mem_union_left _ (mem_inter.mpr ⟨(mem_neighborFinset _ _ _).mpr
      ⟨hh.1,mem_sdiff.mpr ⟨hh.2,hv⟩⟩,hz⟩)

lemma guard (h : Branch G H M U X d k l m a o T E) (he : E = T ∩ kernelSet H U)
    (hd : Pool.Large d) (hr : Transfer.Large r d) (hk : Stage.minimum d ≤ k)
    (hx : Off H T E d k X) (hl : (l:ℝ) ≤ 10 * log d)
    {p : ℕ} (hp : (p:ℝ) ≤ 4 * log d) (hg : H ≤ G)
    (hy : ∀ A : SimpleGraph V, A ≤ G → ∀ v, (degIn A X' v : ℝ) ≤ degIn A X v + 4*(p:ℝ)) :
    Guard H U X' d k T := by
  have hn := hr.pos
  have hu := portion_degree h.directed h.quota H
  have hz : log d ^ 12 ≤ k := by
    have hh := pow_le_pow_left₀ hn.le hd.log 12
    linarith only [hh,Waiting.min_cost hd hk, pow_nonneg hd.regular.pos.le 12]
  have hb : blockBound d l ≤ 161 * (1 / log d) := by
    unfold blockBound
    have hh := toll_le hr hl
    rw [show 160 / log d = 160 * (1 / log d) by ring] at hh
    linarith only [hh]
  have hs (v : V) := (kernel_bound h v).trans
    (mul_le_mul_of_nonneg_right hb (Nat.cast_nonneg _))
  refine ⟨hu,?_,?_,?_⟩
  · rw [← he]; exact kernel_large h hd hk
  · intro v
    have ht := hy _ ((portion_sub H T).trans hg) v
    have hw : (portion H E).degree v ≤ 2*k :=
      portion_degree (h.directed.sub h.set)
        ⟨fun x i => (card_le_card (occupied_sub h.set)).trans (h.quota.size x i)⟩ H v
    have hw' : ((portion H E).degree v:ℝ) ≤ 2*k := by exact_mod_cast hw
    linarith only [ht,partition (H := H) (T := T) E X v,hx v,hs v,small_errors hr hp hz,
      mul_le_mul_of_nonneg_left hw' (by positivity : 0 ≤ 161 * (1 / log d))]
  · rw [← he]
    intro v
    by_cases hv : (portion H E).degree v = 0
    · have hh : degIn (portion H E) X' v ≤ (portion H E).degree v := card_le_card inter_subset_left
      rw [hv, Nat.cast_zero, mul_zero]
      exact_mod_cast hh.trans hv.le
    have ht := hy _ ((portion_sub H E).trans hg) v
    linarith only [ht,hs v, small_errors hr hp (kernel_large h hd hk v hv)]

end LinearArboricity.Payment.Coarse
