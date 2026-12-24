import LinearArboricity.ChannelLevel
import LinearArboricity.CountBook

/-! The capacity inequalities imply the hypothesis of every tag
test at a vertex. -/

open Finset
open scoped Classical

namespace LinearArboricity.Channel
open Balance Splitting Signs

universe u

variable {V J I U C : Type u} [Fintype V] [Fintype J] [Fintype I] [Fintype U]
    [Fintype C]

variable (l : Labels U J I V) (a : I → Bool → Sym2 V → V × C)
    {A : I → Finset (Sym2 V)} {f : I → Sym2 V → ℝ}

variable {l a} {z : Arc V I U → ℤ} {B : Node V J I C → ℤ}

variable {T E : I → Finset (Sym2 V)} {o : I → V → V → Bool}
    {M : Finset (Sym2 V)} {c : I → V → V → C}
    {k : ℕ} {H : Node V J I (Option C) → ℤ}

open Potential
open Payment Fragments Scale

variable {d K n : ℕ} {D : J → Task V K} {q t : ℝ} {X : Finset V}

omit [Fintype I] [Fintype V] in
theorem sizes (l : Labels U J I V) (i : I) (v : V) :
    ∑ j, (pile l j i v).card =
      (stripe l i v false).card + (stripe l i v true).card := by
  let S := univ.filter (fun x => l.grp x = i ∧ l.vtx x = v)
  have he (b) : stripe l i v b = Balance.piece S l.dir b := by
    ext x
    simp [S,stripe,Balance.piece,and_assoc]
  rw [he,he,Balance.piece_count]
  simp_rw [pile_size,card_filter]
  rw [sum_comm]
  unfold S
  rw [card_filter]
  refine sum_congr rfl fun x _ => ?_
  by_cases hh : l.grp x = i ∧ l.vtx x = v <;> simp [hh]

omit [Fintype I] [Fintype V] in
theorem Fits.all (h : Fits l T o k) (i : I) (v : V) :
    ∑ j, ((pile l j i v).card : ℝ) ≤ 2*k := by
  rw [← Nat.cast_sum,sizes]
  have hl := h i v false
  have hr := h i v true
  exact_mod_cast (show (stripe l i v false).card + (stripe l i v true).card ≤ 2*k by omega)

omit [Fintype I] [Fintype V] in
theorem Fits.enough (h : Fits l T o k) :
    Enough (fun j i v => (pile l j i v).card) k := by
  intro j i v
  exact (single_le_sum (f := fun a => ((pile l a i v).card : ℝ))
    (fun _ _ => by positivity) (mem_univ j)).trans (h.all i v)

theorem Fits.room (h : Fits l T o k) {s : ℕ} {M : J → V → ℕ}
    (p : Book D M d q t (fun j i v => (pile l j i v).card) k s) :
    Room (pile l) D k := by
  refine ⟨h.all,fun j i v hv => ?_⟩
  exact card_eq_zero.mp (p.absent j i v hv)

end LinearArboricity.Channel
