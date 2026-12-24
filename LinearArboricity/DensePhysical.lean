import LinearArboricity.DenseStrands
import LinearArboricity.Regular

/-! Translate strand coordinates back to physical layers and labels.
Every pair of vertices in the complete graph has exactly one color. -/

open scoped Classical

namespace LinearArboricity.Dense.Template

abbrev Ink (n : ℕ) := Batch × Label n

variable {n : ℕ}

def toRow (k : Layer) (c a : Label n) : Label n :=
  if k.val % 2 = 0 then a else row c a

def fromRow (k : Layer) (c a : Label n) : Label n :=
  if k.val % 2 = 0 then a else column c a

noncomputable def coordinates (i : Ink n) : Point n ≃ Point n where
  toFun a := ((order i.1).symm a.1, toRow ((order i.1).symm a.1) i.2 a.2)
  invFun v := (order i.1 v.1, fromRow v.1 i.2 v.2)
  left_inv := by
    rintro ⟨k, a⟩
    simp [fromRow, toRow]
    split <;> simp
  right_inv := by
    rintro ⟨k, a⟩
    simp [fromRow, toRow]
    split <;> simp

noncomputable def path (i : Ink n) : SimpleGraph (Point n) :=
  (strandGraph i.2).comap (coordinates i)

lemma path_connected [NeZero n] (hc : Nat.Coprime n 30) (i : Ink n) : (path i).Connected := by
  let e := (SimpleGraph.Iso.comap (coordinates i) (strandGraph i.2)).symm
  exact (connected hc i.2).map e.toHom e.surjective

lemma path_linear [NeZero n] (hc : Nat.Coprime n 30) (i : Ink n) : IsLinearForest (path i) :=
  (linear hc i.2).pullback (coordinates i).toEmbedding

lemma toRow_eq {k l : Layer} (hs : consecutive k l) (c a b : Label n) :
    toRow k c a = toRow l c b ↔ c = if k.val % 2 = 0 then color a b else color b a := by
  by_cases hk : k.val % 2 = 0
  · have hl := (opposite hs).mp hk
    simp only [toRow, if_pos hk, if_neg hl]
    constructor
    · intro he
      rw [he]
      exact (color_column c (row c b)).symm.trans (by rw [column_row])
    · rintro rfl
      apply column_injective (color a b)
      rw [column_color, column_row]
  · have hl := (opposite (consecutive_symm hs)).mpr hk
    simp only [toRow, if_neg hk, if_pos hl]
    constructor
    · intro he
      rw [← he]
      exact (color_column c (row c a)).symm.trans (by rw [column_row])
    · rintro rfl
      apply column_injective (color b a)
      rw [column_row, column_color]

lemma cross_adj {l k : Layer} (hne : k ≠ l) (j : Batch) (c a b : Label n) :
    (path (j, c)).Adj (k, a) (l, b) ↔
      (k.val + l.val) % 22 / 2 = j.val ∧
        c = if ((order j).symm k).val % 2 = 0 then color a b else color b a := by
  have he : (order j).symm k ≠ (order j).symm l := fun h => hne ((order j).symm.injective h)
  simp only [path, SimpleGraph.comap_adj, coordinates, Equiv.coe_fn_mk, strandGraph, he,
    false_and, or_false, position_step j hne]
  exact and_congr_right (fun hs => toRow_eq hs c a b)

lemma internal_adj {k : Layer} {a b : Label n} (hne : a ≠ b) (j : Batch) (c : Label n) :
    (path (j, c)).Adj (k, a) (k, b) ↔
      ((order j).symm k = 0 ∧ rho c a = b) ∨
      ((order j).symm k = 21 ∧ sigma c a = b) := by
  have hs : ¬ consecutive ((order j).symm k) ((order j).symm k) := fun h => consecutive_ne h rfl
  have ht : toRow ((order j).symm k) c a ≠ toRow ((order j).symm k) c b := by
    unfold toRow
    split
    · exact hne
    · exact fun h => hne (row_injective c h)
  simp only [path, SimpleGraph.comap_adj, coordinates, Equiv.coe_fn_mk, strandGraph, hs,
    false_and, false_or, true_and, ne_eq, ht, not_false_eq_true]
  apply or_congr
  · apply and_congr_right
    intro h
    rw [h]
    rfl
  · apply and_congr_right
    intro h
    rw [h]
    change lastRow c (row c a) = row c b ↔ _
    rw [lastRow, column_row, (row_injective c).eq_iff]

end LinearArboricity.Dense.Template
