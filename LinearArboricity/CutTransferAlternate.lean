import LinearArboricity.CutTransferCycles

/-! Reading a directed alternating circuit as two indexed matchings. -/

open Finset
open scoped Classical

namespace LinearArboricity.Cut.Quad

variable {U : Type*} {R : U → U → Prop} {S A B D H : Finset U} {c : U → Bool}
    {d k r : ℕ} {u v x y : U}

variable {n : ℕ}

def cyclic (hn : 2 ≤ n) (i : ℕ) : Fin n := ⟨i%n, Nat.mod_lt _ (by omega)⟩

theorem alternate {P : List U} (h : Circuit R S x P)
    (hn : 2 ≤ n) (he : P.length + 1 = 2*n) :
    ∃ a b : Fin n → U, a (cyclic hn 0) = x ∧ Function.Injective a ∧ Function.Injective b ∧
      (∀ j, a j ∈ S) ∧ (∀ j, b j ∈ S) ∧ (∀ j, R (a j) (b j)) ∧
      ∀ j, R (b j) (a (cyclic hn (j.val + 1))) := by
  let L := x :: P
  have hl : L.length = 2*n := he
  have hc : (L ++ [x]).IsChain R := h.chain
  have hd : L.Nodup := h.distinct
  have hs : ∀ a ∈ L, a ∈ S := h.inside
  let a (j : Fin n) := L[2*j.val]'(by omega)
  let b (j : Fin n) := L[2*j.val+1]'(by omega)
  refine ⟨a,b,?_,?_,?_,?_,?_,?_,?_⟩
  · simp [a,cyclic,L]
  · intro i j hij
    unfold a at hij
    rw [hd.getElem_inj_iff] at hij
    exact Fin.ext (by omega)
  · intro i j hij
    unfold b at hij
    rw [hd.getElem_inj_iff] at hij
    exact Fin.ext (by omega)
  · exact fun _ ↦ hs _ (List.getElem_mem _)
  · exact fun _ ↦ hs _ (List.getElem_mem _)
  · intro j
    have hh := List.isChain_iff_getElem.mp hc (2*j.val) (by simp [hl])
    rw [List.getElem_append_left (by omega), List.getElem_append_left (by omega)] at hh
    exact hh
  · intro j
    have hh := List.isChain_iff_getElem.mp hc (2*j.val+1) (by simp [hl]; omega)
    rw [List.getElem_append_left (by omega)] at hh
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ (Nat.succ_lt_succ j.isLt)) with hi | hi
    · rw [List.getElem_append_left (by omega)] at hh
      unfold a b cyclic
      simp only [Nat.mod_eq_of_lt hi]
      convert hh using 1
    · rw [List.getElem_append_right (by omega)] at hh
      have hh' : 2*j.val+1+1-L.length = 0 := by omega
      simp only [hh',List.getElem_cons_zero] at hh
      change j.val + 1 = n at hi
      rw [hi]
      simpa [a,b,cyclic,L] using hh

end LinearArboricity.Cut.Quad
