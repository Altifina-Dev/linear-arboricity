import LinearArboricity.FullDetachHost

/-! The marked conclusions of Theorems 4.2 and 2.1. In both, R is
the set E₁ ∖ E₀ and each edge in R has its own new vertex. -/

open Finset SimpleGraph Real
open scoped Classical

namespace LinearArboricity.Cycles.Detach

universe u

variable {V U W : Type u} {G H : SimpleGraph V} {f : U → V} {Q : U → Prop}

variable [Fintype V] [Fintype W]

abbrev Edge (R : SimpleGraph V) := ↥R.edgeFinset

/-- Detach the copy of R in H. Its leaf vertices are named using the
original edges of R. -/
noncomputable def larger (H : SimpleGraph W) (g : V ↪ W) (R : SimpleGraph V)
    (x : Sym2 V → V) :=
  augment (H \ R.map g) (fun e : Edge R ↦ g (x e)) (fun _ ↦ True)

noncomputable def graph (G R : SimpleGraph V) (x : Sym2 V → V) :=
  augment (G \ R) (fun e : Edge R ↦ x e) (fun _ ↦ True)

def both (g : V ↪ W) (U : Type u) : V ⊕ U ↪ W ⊕ U :=
  ⟨Sum.map g id,g.injective.sumMap Function.injective_id⟩

variable {n q : ℕ}

structure Witness (G E : SimpleGraph V) (x : Sym2 V → V) (cl : Sym2 V → Sym2 V)
    (A : Finset (Finset V)) (d : ℕ) (θ : ℝ)
    (R : SimpleGraph V) (g : V ↪ W) (H : SimpleGraph W)
    (F : Fin q → SimpleGraph (W ⊕ Edge R)) (r : Fin q)
    (B M : SimpleGraph (W ⊕ Edge R)) (T : Fin n → SimpleGraph (W ⊕ Edge R)) : Prop where
  subset : R ≤ E
  copy : G ≤ H.comap g
  host : Host (G \ R) A d θ (g.trans (old (Edge R))) (larger H g R x) F r B M T
  index : ∃ C, Index F r C ∧ ∀ i, T i ≤ C i
  kept : (E \ R).map (g.trans (old (Edge R))) ≤ F r
  avoid : ∀ e : Edge R, ¬(F r).Adj (.inl (g (x e))) (.inr e)
  distinct : ∀ i, ∀ e e' : Edge R, cl e = cl e' → (F i).Adj (.inl (g (x e))) (.inr e) →
    (F i).Adj (.inl (g (x e'))) (.inr e') → e = e'

structure Conclusion (G E : SimpleGraph V) (x : Sym2 V → V) (cl : Sym2 V → Sym2 V)
    (A : Finset (Finset V)) (θ : ℝ) (R : SimpleGraph V)
    (F : Fin q → SimpleGraph (V ⊕ Edge R)) (r : Fin q) : Prop where
  subset : R ≤ E
  partition : Partitions (graph G R x) F
  receiver : ∀ S ∈ A, θ / 200 * S.card ≤
    ((S.filter fun v ↦ (F r).degree (.inl v) ≤ 1).card : ℝ)
  kept : (E \ R).map (old (Edge R)) ≤ F r
  avoid : ∀ e : Edge R, ¬(F r).Adj (.inl (x e)) (.inr e)
  distinct : ∀ i, ∀ e e' : Edge R, cl e = cl e' → (F i).Adj (.inl (x e)) (.inr e) →
    (F i).Adj (.inl (x e')) (.inr e') → e = e'


def Input (G E : SimpleGraph V) (x : Sym2 V → V) (cl : Sym2 V → Sym2 V)
    (A : Finset (Finset V)) (d : ℕ) (θ ρ ε : ℝ) :=
  (∀ v, G.degree v ≤ d) ∧
  (∀ Y : Finset V, (Y.card : ℝ) ≤ (1 + θ) * d → Cluster.Sparse G d ρ Y) ∧
  ExteriorFamily A d ∧ Marked G E x cl d ε

def WithLists (G E : SimpleGraph V) (x : Sym2 V → V) (cl : Sym2 V → Sym2 V)
    (A : Finset (Finset V)) (d q : ℕ) (θ : ℝ) :=
  ∃ (R : SimpleGraph V) (W : Type u) (_ : Fintype W) (g : V ↪ W) (H : SimpleGraph W)
    (F : Fin q → SimpleGraph (W ⊕ Edge R)) (r : Fin q)
    (B M : SimpleGraph (W ⊕ Edge R)) (n : ℕ) (T : Fin n → SimpleGraph (W ⊕ Edge R)),
    Witness G E x cl A d θ R g H F r B M T

/-- The uniform statement of Theorem 4.2, including designated ends and classes. -/
def ListHostTheorem : Prop :=
  ∀ θ ρ : ℝ, 0 < θ → θ < 1 / 10 → 0 < ρ → ρ < 1 / 10 →
    ∃ ε : ℝ, 0 < ε ∧ ∃ D : ℕ, ∀ k : ℕ, D ≤ 2*k+1 →
    ∀ {V : Type u} [Fintype V] (G E : SimpleGraph V) (x : Sym2 V → V) (cl : Sym2 V → Sym2 V)
      (A : Finset (Finset V)), Input G E x cl A (2*k+1) θ ρ ε →
        WithLists G E x cl A (2*k+1) (k+1) θ

/-- The uniform statement of Theorem 2.1, with no change of old vertices. -/
def ExteriorTheorem : Prop :=
  ∀ θ ρ : ℝ, 0 < θ → θ < 1 / 10 → 0 < ρ → ρ < 1 / 10 →
    ∃ ε : ℝ, 0 < ε ∧ ∃ D : ℕ, ∀ k : ℕ, D ≤ 2*k+1 →
    ∀ {V : Type u} [Fintype V] (G E : SimpleGraph V) (x : Sym2 V → V) (cl : Sym2 V → Sym2 V)
      (A : Finset (Finset V)), Input G E x cl A (2*k+1) θ ρ ε →
        ∃ (R : SimpleGraph V) (F : Fin (k+1) → SimpleGraph (V ⊕ Edge R)) (r : Fin (k+1)),
          Conclusion G E x cl A θ R F r

end LinearArboricity.Cycles.Detach
