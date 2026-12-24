import LinearArboricity.Construction
import LinearArboricity.FullSocketFill

/-! All old edges, the receiver and its initial units, the actual
cycle lists and a separate color for each socket in a class. -/

open Finset SimpleGraph Real
open scoped Classical

namespace LinearArboricity.Cycles

open Scale Stage Sockets

universe u

variable {V : Type u} [Fintype V] {d q r : ℕ} {ks : List ℕ}
    {G B N : SimpleGraph V} {A : Finset (Finset V)} {X : Finset V} {θ : ℝ}

def MarkedOutput (σ : Spec V) (S : Bag V) (G : SimpleGraph V) (A : Finset (Finset V)) (q d : ℕ) (θ : ℝ)
    (B N : SimpleGraph V) (X : Finset V) (ks : List ℕ) (r : ℕ) : Prop :=
  ∃ (F : Fin (q + 1) → SimpleGraph V) (i : Fin (q + 1)) (Z : Finset V),
    Coloring G F i ∧ B ⊔ N ≤ F i ∧
    (∃ W, Painted σ S F W ∧ W i = ∅) ∧ Preserved B N (F i) X Z A ∧
    ∀ (n : ℕ) (C : Fin n → SimpleGraph V), Index F i C →
      ∃ (L : Fin n → SimpleGraph V) (k : Fin n → Kind)
        (phase : Fin n → Fin ks.length) (H : SimpleGraph V),
        (∀ j, L j ≤ C j) ∧ (∀ j ∈ family k Kind.rest, L j ≤ H) ∧
        (∀ x, H.degree x ≤ 2 * r) ∧
        (∀ t x, ∑ j ∈ (family k Kind.large).filter (fun j => phase j = t),
          ((L j).degree x : ℝ) ≤ (1 + 2 / log d) * tau d * (2 * ks.get t)) ∧
        (∀ t x, (((family k Kind.small).filter
          (fun j => phase j = t ∧ x ∈ (L j).support)).card : ℝ) ≤
          4 * tau d ^ 2 * ks.get t) ∧
        Lengths L k Z d θ (tau d) (L2 d) ((2 * r + 1 : ℕ) : ℝ)

end LinearArboricity.Cycles
