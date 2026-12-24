import LinearArboricity.Decompose

/-! A weighted count of walks in a locally sparse graph. Traversing an
edge in reverse replaces its weight by its reciprocal. Thus at least one
orientation of every walk has weight at least one. -/

open Finset SimpleGraph
open scoped Classical

namespace LinearArboricity.Potential

universe u

variable {V : Type u} {G : SimpleGraph V} {x y z : V}

noncomputable def price (w : V → V → ℝ) {x y : V} (p : G.Walk x y) :=
  (p.darts.map fun a => w a.fst a.snd).prod

@[simp] theorem price_nil (w : V → V → ℝ) (x : V) :
    price w (.nil : G.Walk x x) = 1 := rfl

theorem price_cons (w : V → V → ℝ) (e : G.Adj x y) (p : G.Walk y z) :
    price w (p.cons e) = w x y * price w p := rfl

theorem price_append (w : V → V → ℝ) (p : G.Walk x y) (q : G.Walk y z) :
    price w (p.append q) = price w p * price w q := by
  simp [price]

theorem price_reverse (w : V → V → ℝ) (U : Finset V)
    (hw : ∀ a ∈ U, ∀ b ∈ U, G.Adj a b → w a b * w b a = 1)
    (p : G.Walk x y) (h : ∀ a ∈ p.support, a ∈ U) :
    price w p * price w p.reverse = 1 := by
  induction p with
  | nil => simp
  | @cons a b c e p ih =>
    have h' (x) (hx : x ∈ p.support) : x ∈ U := h x (List.mem_cons_of_mem _ hx)
    have hh := hw a (h a List.mem_cons_self) b (h' b p.start_mem_support) e
    rw [price_cons,Walk.reverse_cons,price_append,price_cons,price_nil,mul_one]
    rw [mul_assoc, ← mul_assoc (price w p), ih h', one_mul, hh]

theorem price_nonneg (w : V → V → ℝ) (hw : ∀ a b, 0 ≤ w a b) (p : G.Walk x y) :
    0 ≤ price w p := by
  induction p with
  | nil => simp
  | cons e p ih => exact mul_nonneg (hw _ _) ih

abbrev Record (V : Type u) := Finset V × Finset (Sym2 V)

noncomputable def record (p : G.Walk x y) : Record V := (p.support.toFinset,p.edges.toFinset)

theorem record_reverse (p : G.Walk x y) : record p.reverse = record p := by
  simp [record]

variable [Fintype V]

structure Weights (G : SimpleGraph V) (U : Finset V) (w : V → V → ℝ) (D : ℝ) : Prop where
  positive : 0 ≤ D
  nonneg : ∀ a b, 0 ≤ w a b
  both : ∀ a ∈ U, ∀ b ∈ U, G.Adj a b → w a b * w b a = 1
  bound : ∀ a ∈ U, ∑ b ∈ G.neighborFinset a ∩ U, w a b ≤ D

end LinearArboricity.Potential
