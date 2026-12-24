import LinearArboricity.History

/-! Each virtual edge survives until precisely one of the recorded
groups. This gives both the exact tag counts in §8.5 and the initial
pool degree estimate. -/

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

variable {L' N' : SimpleGraph V} {X' : Finset V} {R : Finset (Sym2 V)}
    {F : Fin ks.length → Finset (Sym2 V)}

omit [Fintype J] in
theorem RecordDivision.tag_sum (h : RecordDivision G H L N X U T E o a d k u l m
      (tagCat A junk X) μ w P B Z)
    (hb : Body.Bundle W d A H) (hj : D ∈ A)
    (hs : E ⊆ kernelSet H U) (x : V) :
    (portion D T).degree x =
      (portion D (Z true)).degree x + (portion D (Z false)).degree x := by
  let S := (portion D T).neighborFinset x
  let Q := fun i => (portion D (Z i)).neighborFinset x
  have he (y : V) (j : Bool) : y ∈ Q j ↔ y ∈ S ∧ y ∉ Q (!j) := by
    simp only [Q,S,mem_neighborFinset,portion]
    by_cases ha : D.Adj x y
    · have he : s(x,y) ∉ B.image Subtype.val := by
        intro he
        obtain ⟨e,_,he⟩ := mem_image.mp he
        apply no_virtual hb hj (E := E)
          (fun e he => mem_edgeFinset.mp (mem_filter.mp (hs he)).1) ha
        rw [← he]
        exact h.kernel e.property
      rw [h.divide s(x,y) j,mem_sdiff]
      simp [ha,he]
    · simp [ha]
  have hu : S = Q true ∪ Q false := by
    ext y
    rw [mem_union]
    have ht := he y true
    have hf := he y false
    simp only [Bool.not_false,Bool.not_true] at ht hf
    tauto
  have hd : Disjoint (Q true) (Q false) :=
    disjoint_left.mpr fun y hy => ((he y true).mp hy).2
  exact (congrArg Finset.card hu).trans (card_union_of_disjoint hd)

theorem cons_total {ν : Type*} {n : ℕ} (a : ν) (F : Fin n → ν) (f : ν → ℕ) :
    (∑ i : Fin (n+1), f (Fin.cons (α := fun _ => ν) a F i)) =
      f a + ∑ i, f (F i) := by
  rw [Fin.sum_univ_succ]
  simp

omit [Fintype J] in
theorem History.tagged_aux (h : History G H U d m a o (tagCat A junk) μ w
      L N X l k ks s T E L' N' X' R F) (hb : Body.Bundle W d A H)
    (ht : EvenTags A d k T) :
    EvenTags A d s R ∧ (∀ i, EvenTags A d (ks.get i) (F i)) ∧
      ∀ D ∈ A, ∀ x, (portion D T).degree x =
        (portion D R).degree x + ∑ i, (portion D (F i)).degree x := by
  induction h with
  | stop _ _ _ _ =>
    refine ⟨ht,fun i => Fin.elim0 i,?_⟩
    simp
  | @step L N X l k u ks s T E P B Y L' N' X' R F split h _ div _ _ ih =>
    have hu := ht.child hb h.kernel h.directed split (div.counts true)
    have hv := ht.child hb h.kernel h.directed split (div.counts false)
    obtain ⟨hr,hs,hh⟩ := ih hv
    refine ⟨hr,?_,?_⟩
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · simpa [costs] using hu
      · simpa using hs j
    · intro D hj x
      rw [div.tag_sum hb hj h.kernel,hh D hj x]
      have hc := cons_total (Y true) F (fun Q => (portion D Q).degree x)
      exact (by omega : (portion D (Y true)).degree x + ((portion D R).degree x +
        ∑ i, (portion D (F i)).degree x) = (portion D R).degree x +
        ((portion D (Y true)).degree x + ∑ i, (portion D (F i)).degree x)) |>.trans
          (congrArg ((portion D R).degree x + ·) hc.symm)

omit [Fintype J] in
theorem History.tagged (h : History G H U d m a o (tagCat A junk) μ w
      L N X l k ks s (edgeList W) E L' N' X' R F) (hb : Body.Bundle W d A H)
    (he : d = 2*k+1) (hk : 0 < k) (hj : D ∈ A) :
    Waiting.Tagged D d s ks (fun i x => (portion D (F i)).degree x)
      (fun x => (portion D R).degree x) := by
  obtain ⟨hr,hs,hh⟩ := h.tagged_aux hb (initial_even hb he hk)
  refine ⟨fun i => hs i D hj,hr D hj,fun x => ?_⟩
  have hu := congrArg (fun Q : SimpleGraph V => Q.degree x) (portion_full (hb.family.sub D hj))
  exact hu.symm.trans (hh D hj x)

end LinearArboricity.Splitting
