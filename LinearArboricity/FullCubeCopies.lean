import LinearArboricity.FullCube
import LinearArboricity.SparseCompletion

/-! Coordinates of the copies in the iterated double. The graph F
consists of the original edges, and each edge of H outside F changes
exactly one bit and preserves the vertex of G. -/

open Finset SimpleGraph LinearArboricity.Body
open scoped Classical

namespace LinearArboricity.Cube

universe u v

variable {V W : Type u} {I : Type v} {G : SimpleGraph V} {H F : SimpleGraph W}
    {p : W → V} {w : W → I → Bool}

structure Copies (G : SimpleGraph V) (H F : SimpleGraph W)
    (p : W → V) (w : W → I → Bool) : Prop where
  joint : ∀ x y, p x = p y → w x = w y → x = y
  full : ∀ a b, ∃ x, p x = a ∧ w x = b
  sub : F ≤ H
  original : ∀ x y, F.Adj x y ↔ w x = w y ∧ G.Adj (p x) (p y)
  added : ∀ ⦃x y⦄, (H \ F).Adj x y → p x = p y ∧ (graph I).Adj (w x) (w y)

lemma Copies.cube (h : Copies G H F p w) : Splits (H \ F) :=
  split_copies h.joint h.added

lemma start (G : SimpleGraph V) :
    Copies G G G id (fun _ (_ : Empty) => false) where
  joint _ _ h _ := h
  full a _ := ⟨a,rfl,funext fun i => i.elim⟩
  sub := le_rfl
  original _ _ := ⟨fun h => ⟨rfl,h⟩,fun h => h.2⟩
  added _ _ h := (h.2 h.1).elim

def prepend (w : W → I → Bool) (x : W × Bool) : Option I → Bool
  | none => x.2
  | some i => w x.1 i

lemma prepend_eq {x y : W × Bool} :
    prepend w x = prepend w y ↔ x.2 = y.2 ∧ w x.1 = w y.1 := by
  constructor
  · intro h
    exact ⟨congrFun h none,funext fun i => congrFun h (some i)⟩
  · rintro ⟨h,h'⟩
    funext i
    cases i with
    | none => exact h
    | some i => exact congrFun h' i

lemma prepend_old {x y : W × Bool} (h : x.2 = y.2)
    (he : (graph I).Adj (w x.1) (w y.1)) :
    (graph (Option I)).Adj (prepend w x) (prepend w y) := by
  obtain ⟨i,hi,hu⟩ := he
  refine ⟨some i,hi,?_⟩
  rintro (_|j) hj
  · exact (hj h).elim
  · exact congrArg some (hu j hj)

lemma prepend_new {x y : W × Bool} (h : x.1 = y.1) (he : x.2 ≠ y.2) :
    (graph (Option I)).Adj (prepend w x) (prepend w y) := by
  refine ⟨none,he,?_⟩
  rintro (_|j) hj
  · rfl
  · exact (hj (congrArg (fun z => w z j) h)).elim

variable [Fintype W]

lemma Copies.next (h : Copies G H F p w) (d : ℕ) :
    Copies G (double H d) (double F 0) (p ∘ Prod.fst) (prepend w) where
  joint x y ha hb := Prod.ext (h.joint _ _ ha (prepend_eq.mp hb).2) (prepend_eq.mp hb).1
  full a b := by
    obtain ⟨x,hx,hb⟩ := h.full a (fun i => b (some i))
    refine ⟨(x,b none),hx,funext ?_⟩
    rintro (_|i)
    · rfl
    · exact congrFun hb i
  sub := by
    rintro _ _ (⟨he,hf⟩|⟨_,_,hf⟩)
    · exact Or.inl ⟨he,h.sub hf⟩
    · exact (Nat.not_lt_zero _ hf).elim
  original x y := by
    simp only [double,Nat.not_lt_zero,and_false,or_false,Function.comp_apply,
      h.original,prepend_eq,and_assoc]
  added := by
    rintro x y ⟨he,hn⟩
    rcases he with ⟨hb,ha⟩ | ⟨ha,hb,_⟩
    · obtain ⟨hp,hw⟩ := h.added (x := x.1) (y := y.1)
        ⟨ha,fun ht => hn (Or.inl ⟨hb,ht⟩)⟩
      exact ⟨hp,prepend_old hb hw⟩
    · exact ⟨congrArg p ha,prepend_new ha hb⟩

end LinearArboricity.Cube
