import LinearArboricity.CoarseChain
import LinearArboricity.VirtualEdges

/-! Recording the actual groups and the final receiver. A chain was a
statement of existence. The indices of a history also expose its outputs. -/

open Finset SimpleGraph
open scoped Classical

namespace LinearArboricity.Splitting
open Potential

universe u v
variable {V : Type u} [Fintype V] {C : Type v} [Fintype C]
    {G H : SimpleGraph V} {U X : Finset V} {o : V → V → Bool}
    {T E Y M : Finset (Sym2 V)} {c : V → V → C} {e : Sym2 V}
    {i j : Bool} {x y : V} {k d K : ℕ}

variable {b : Sym2 V → Bool} {α : ℝ} {f : Sym2 V → ℝ} {p : C}

variable {P : Finset (Sym2 V)} {B : Finset ↥P} {a : V → V → ℕ}
    {m : ℝ} {g l : ℕ} {cost : Bool → ℕ}

open Transfer Protect Signs Scale

variable {L N : SimpleGraph V} {J : Type*} [Fintype J] {μ : J → V → ℝ} {w : J → ℝ}
    {r : V → ℕ} {u : ℕ} {Z : Bool → Finset (Sym2 V)}

variable {ks : List ℕ} {s : ℕ} {cat : Finset V → V → V → C}

variable {A : Finset (SimpleGraph V)} {D W : SimpleGraph V} {v : V}
    {junk : Finset V → V → V → Bool × Bool}

/-- A completed step records the partition and the transfer. Each
child in the history carries its own absolute bounds. The relative
estimate comparing two balls is used only while building the children. -/
structure RecordDivision (G H L N : SimpleGraph V) (X U : Finset V) (T E : Finset (Sym2 V))
    (o : V → V → Bool) (a : V → V → ℕ) (d k u l : ℕ) (m : ℝ)
    (c : V → V → C) (μ : J → V → ℝ) (w : J → ℝ) (P : Finset (Sym2 V))
    (B : Finset ↥P) (Y : Bool → Finset (Sym2 V)) : Prop where
  eligible : Eligible G N P d
  kernel : P ⊆ E
  receiver : Transfer.Receiver G (enlarge L N B) (remain N B) (X ∪ Transfer.blocked N B)
  fresh : Disjoint X (Transfer.blocked N B)
  measure : ∀ j, ∑ v ∈ Transfer.blocked N B, μ j v ≤ 2 / Real.log d ^ 3 * w j
  separated : ∀ e ∈ B, ∀ e' ∈ B, e' ∈ near G P e → e' = e
  divide : Balance.Divide (T \ B.image Subtype.val) Y
  counts : ∀ j, Allocated T E (B.image Subtype.val) o c ((u : ℝ)/k) (Y j) j (costs k u j)

omit [Fintype C] [Fintype J] in
theorem Division.record (h : Division G H L N X U T E o a d k u l m c μ w P B Z) :
    RecordDivision G H L N X U T E o a d k u l m c μ w P B Z :=
  ⟨h.eligible,h.kernel,h.receiver,h.fresh,h.measure,h.separated,h.divide,h.counts⟩

omit [Fintype C] [Fintype J] in
theorem RecordDivision.round (h : RecordDivision G H L N X U T E o a d k u l m c μ w P B Z) :
    Round G N P (fun _ : Empty => fun _ => 0) ∅ d B :=
  ⟨h.separated,fun i => i.elim,by simp⟩

inductive History (G H : SimpleGraph V) (U : Finset V) (d : ℕ) (m : ℝ)
    (a : V → V → ℕ) (o : V → V → Bool) (cat : Finset V → V → V → C)
    (μ : J → V → ℝ) (w : J → ℝ) :
    SimpleGraph V → SimpleGraph V → Finset V → ℕ → ℕ → (ks : List ℕ) → ℕ →
      Finset (Sym2 V) → Finset (Sym2 V) → SimpleGraph V → SimpleGraph V → Finset V →
      Finset (Sym2 V) → (Fin ks.length → Finset (Sym2 V)) → Prop where
  | stop {L N X l k T E} (lo : 2 * Stage.minimum d ≤ k) (hi : k < 3 * Stage.minimum d)
      (h : Branch G H N U X d k l m a o T E) (hr : Transfer.Receiver G L N X) :
      History G H U d m a o cat μ w L N X l k [] k T E L N X T Fin.elim0
  | step {L N X l k u ks s T E P B Y L' N' X' R F} (split : Stage.Split (Stage.minimum d) k u)
      (h : Branch G H N U X d k l m a o T E) (hr : Transfer.Receiver G L N X)
      (div : RecordDivision G H L N X U T E o a d k u l m (cat X) μ w P B Y)
      (group : Branch G H (remain N B) U (X ∪ Transfer.blocked N B) d u (l+1)
        m a o (Y true) (Y true ∩ E))
      (tail : History G H U d m a o cat μ w (enlarge L N B) (remain N B)
        (X ∪ Transfer.blocked N B) (l+1) (k-u) ks s (Y false) (Y false ∩ E) L' N' X' R F) :
      History G H U d m a o cat μ w L N X l k (u :: ks) s T E L' N' X' R (Fin.cons (Y true) F)

variable {L' N' : SimpleGraph V} {X' : Finset V} {R : Finset (Sym2 V)}
    {F : Fin ks.length → Finset (Sym2 V)}

omit [Fintype C] [Fintype J] in
theorem Chain.record (h : Chain G H U d m a o cat μ w L N X l k ks s T E) :
    ∃ L' N' X' R F, History G H U d m a o cat μ w L N X l k ks s T E L' N' X' R F := by
  induction h with
  | stop lo hi h hr => exact ⟨_,_,_,_,_,.stop lo hi h hr⟩
  | step split h hr div group _ ih =>
    obtain ⟨_,_,_,_,_,tail⟩ := ih
    exact ⟨_,_,_,_,_,.step split h hr div.record group tail⟩

omit [Fintype C] [Fintype J] in
theorem History.final (h : History G H U d m a o cat μ w L N X l k ks s T E L' N' X' R F) :
    Transfer.Receiver G L' N' X' ∧ X ⊆ X' ∧ N' ≤ N ∧ L ⊔ N ≤ L' ⊔ N' := by
  induction h with
  | stop _ _ _ hr => exact ⟨hr,Subset.refl _,le_rfl,le_rfl⟩
  | @step L N X l k u ks s T E P B Y L' N' X' R F _ _ _ div _ _ ih =>
    obtain ⟨hr,hx,hn,hu⟩ := ih
    refine ⟨hr,Subset.trans subset_union_left hx,hn.trans (Cycles.keep_le _ _),?_⟩
    rw [div.eligible.expand L B] at hu
    exact (sup_le (le_sup_left.trans le_sup_right) le_sup_left).trans hu

omit [Fintype C] [Fintype J] in
theorem History.loss (h : History G H U d m a o cat μ w L N X l k ks s T E L' N' X' R F)
    (j : J) : (∑ v ∈ X', μ j v) ≤ (∑ v ∈ X, μ j v) +
      ks.length * (2 / Real.log d ^ 3 * w j) := by
  induction h with
  | stop => simp
  | step _ _ _ div _ _ ih =>
    rw [sum_union div.fresh] at ih
    rw [List.length_cons,Nat.cast_add,Nat.cast_one]
    linarith only [ih,div.measure j]

end LinearArboricity.Splitting

/-! Rounding errors for the two copies add up to at most eight
over a whole branch, as required for the tags of every expander. -/

open Finset SimpleGraph
open scoped Classical

namespace LinearArboricity.Splitting
open Potential

universe u v
variable {V : Type u} [Fintype V] {C : Type v} [Fintype C]
    {G H : SimpleGraph V} {U X : Finset V} {o : V → V → Bool}
    {T E Y M : Finset (Sym2 V)} {c : V → V → C} {e : Sym2 V}
    {i j : Bool} {x y : V} {k d K : ℕ}

variable {b : Sym2 V → Bool} {α : ℝ} {f : Sym2 V → ℝ} {p : C}

variable {P : Finset (Sym2 V)} {B : Finset ↥P} {a : V → V → ℕ}
    {m : ℝ} {g l : ℕ} {cost : Bool → ℕ}

open Transfer Protect Signs Scale

variable {L N : SimpleGraph V} {J : Type*} [Fintype J] {μ : J → V → ℝ} {w : J → ℝ}
    {r : V → ℕ} {u : ℕ} {Z : Bool → Finset (Sym2 V)}

variable {ks : List ℕ} {s : ℕ} {cat : Finset V → V → V → C}

variable {A : Finset (SimpleGraph V)} {D W : SimpleGraph V} {v : V}
    {junk : Finset V → V → V → Bool × Bool}

open Real
variable {α : ℝ}

theorem close_child {x y t a : ℝ} (hl : 1/4 ≤ a) (hu : a ≤ 3/4)
    (h : |x - t| ≤ 8) (he : |y - a*x| ≤ 2) : |y - a*t| ≤ 8 := by
  rw [abs_le] at h he ⊢
  have ha : 0 ≤ a := by linarith
  constructor <;> linarith only [mul_le_mul_of_nonneg_left h.1 ha,
    mul_le_mul_of_nonneg_left h.2 ha,hu,he.1,he.2]

theorem Allocated.virtual_error (h : Allocated T E M o (tagCat A junk X) α Y j l)
    (hb : Body.Bundle W d A H) (hj : D ∈ A)
    (hs : E ⊆ kernelSet H U) (ho : DirectedSet T o) (x : V) :
    |((portion D Y).degree x : ℝ) - share α j*(portion D T).degree x| ≤ 2 := by
  have hy := ho.sub (h.subset.trans sdiff_subset)
  have he := h.other x false (.inl D)
  have he' := h.other x true (.inl D)
  rw [← virtual_degree hb hj hs hy x junk X,← virtual_degree hb hj hs ho x junk X,
    Nat.cast_add,Nat.cast_add]
  rw [abs_lt] at he he'
  rw [abs_le]
  constructor <;> linarith only [he.1,he.2,he'.1,he'.2]

def EvenTags (A : Finset (SimpleGraph V)) (d k : ℕ) (T : Finset (Sym2 V)) : Prop :=
  ∀ D ∈ A, Waiting.Balanced D d k (fun v => (portion D T).degree v)

theorem initial_even (h : Body.Bundle W d A H) (he : d = 2*k+1) (hk : 0 < k) :
    EvenTags A d k (edgeList W) := by
  intro D hj
  apply Waiting.Balanced.of_edges (portion_sub _ _)
  intro x
  rw [portion_full (h.family.sub _ hj),Body.share,he,Nat.cast_add,Nat.cast_mul,
    Nat.cast_ofNat,Nat.cast_one,add_sub_cancel_right]
  have hu : 2 * (k : ℝ) ≠ 0 := by positivity
  rw [mul_div_cancel₀ _ hu,sub_self,abs_zero]
  norm_num

theorem EvenTags.child (h : EvenTags A d k T) (hb : Body.Bundle W d A H)
    (hs : E ⊆ kernelSet H U) (ho : DirectedSet T o)
    (hd : Stage.Split (Stage.minimum d) k u)
    (hc : Allocated T E M o (tagCat A junk X) ((u : ℝ)/k) Y j (costs k u j)) :
    EvenTags A d (costs k u j) Y := by
  intro D hj
  apply Waiting.Balanced.of_edges (portion_sub _ _)
  intro x
  obtain ⟨hl,hu⟩ := costs_bounds hd j
  have he := close_child hl hu ((h D hj).close x) (hc.virtual_error hb hj hs ho x)
  rw [(cost_share hd).2.2.2 j]
  convert he using 3
  ring

end LinearArboricity.Splitting
