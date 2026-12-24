import LinearArboricity.FullSocketSum

/-! Simultaneous rounding of class totals, vertex totals and the
original bins. Each socket is an arc from a vertex to a class or
from a class to a vertex, according to its assigned direction. -/

open Finset SimpleGraph
open scoped Classical

namespace LinearArboricity.Sockets
open Balance Potential

universe u v w

variable {V : Type u} {C : Type v} {E : Type w}
    {s : Spec V} {S : Bag V} {o z : Dir V} {T : Finset E}
    {α : ℝ} {a : Bool → E → C} {u : C → V}
    {f : E → ℝ} {b : E → Bool}

def mark (s : Spec V) (o : Dir V) (a : Bool → E → C) (i : Bool) :
    E ⊕ Sym2 V → C ⊕ V ⊕ Sym2 V
  | .inl e => .inl (a i e)
  | .inr e => .inr (if o e = i then .inl (s.site e) else .inr (s.cls e))

def pack (u : C → V) : C ⊕ V ⊕ Sym2 V → V ⊕ Sym2 V :=
  Sum.elim (Sum.inl ∘ u) id

variable (s S o T a u)

theorem real_bin (i : Bool) (c : C) :
    Balance.fiber (T.disjSum S) (mark s o a i) (.inl c) =
      (Balance.fiber T (a i) c).disjSum (∅ : Bag V) := by
  ext e
  cases e <;> simp [Balance.fiber,mark]

theorem socket_bin (i : Bool) (v : V) :
    Balance.fiber (T.disjSum S) (mark s o a i) (.inr (.inl v)) =
      (∅ : Finset E).disjSum (atRow s S o v i) := by
  ext e
  rcases e with e|e
  · simp [Balance.fiber,mark]
  by_cases h : o e = i <;> simp [Balance.fiber,mark,h,atRow,piece,row]

theorem class_bin (i : Bool) (c : Sym2 V) :
    Balance.fiber (T.disjSum S) (mark s o a (!i)) (.inr (.inr c)) =
      (∅ : Finset E).disjSum (atCol s S o c i) := by
  ext e
  rcases e with e|e
  · simp [Balance.fiber,mark]
  cases i <;> cases h : o e <;> simp [Balance.fiber,mark,h,atCol,piece,col]

theorem whole_bin (i : Bool) (v : V) :
    Balance.fiber (T.disjSum S) (pack u ∘ mark s o a i) (.inl v) =
      (Balance.fiber T (u ∘ a i) v).disjSum (atRow s S o v i) := by
  ext e
  rcases e with e|e
  · simp [Balance.fiber,mark,pack]
  by_cases h : o e = i <;> simp [Balance.fiber,mark,pack,h,atRow,piece,row]

theorem split [Fintype V] [Fintype E] [Fintype C]
    (hf : ∀ e ∈ T, 0 ≤ f e ∧ f e ≤ 1) (ha : 0 ≤ α ∧ α ≤ 1) :
    ∃ b z, Decides T f b ∧ Evenly s S o α z ∧
      (∀ i c, Fair (Balance.fiber T (a i) c) f b) ∧
      ∀ i v j (k : ℕ), target (Balance.fiber T (u ∘ a i) v) f j +
          share α j * (atRow s S o v i).card ≤ k →
        (piece (Balance.fiber T (u ∘ a i) v) b j).card +
          (piece (atRow s S o v i) z j).card ≤ k := by
  obtain ⟨w,hw,h⟩ := nested_split (f := Sum.elim f (fun _ => α))
      (T.disjSum S) (mark s o a) (pack u)
      (by rintro (e|e) he; exact hf e (inl_mem_disjSum.mp he); exact ha)
  refine ⟨w ∘ Sum.inl,w ∘ Sum.inr,fun e he => hw (.inl e) (inl_mem_disjSum.mpr he),
    ⟨?_,?_⟩,?_,?_⟩
  · intro v i
    apply right_fair (f := f)
    rw [← socket_bin s S o T a]
    exact (h i).1 _
  · intro c i
    apply right_fair (f := f)
    rw [← class_bin s S o T a]
    exact (h (!i)).1 _
  · intro i c
    apply left_fair (α := α)
    rw [← real_bin s S o T a]
    exact (h i).1 _
  · intro i v j k hk
    have hh := (h i).2 (.inl v)
    rw [whole_bin] at hh
    rw [← target_both] at hk
    have hb := hh.capacity hk
    rwa [piece_both,card_disjSum] at hb

end LinearArboricity.Sockets
