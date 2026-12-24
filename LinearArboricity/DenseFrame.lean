import LinearArboricity.DenseSwitch
import LinearArboricity.DenseTemplate

/-! The template on any set of 22m vertices. The same physical layer
may use a different label permutation for each of the 11 batches. -/

open scoped Classical
open Finset

namespace LinearArboricity.Dense.Template

universe u

variable {V : Type u} {n q m : ℕ}

abbrev Labels (n : ℕ) := Batch → Layer → Equiv.Perm (Label n)

def relabel (r : Labels n) (j : Batch) : Equiv.Perm (Point n) where
  toFun v := (v.1, r j v.1 v.2)
  invFun v := (v.1, (r j v.1).symm v.2)
  left_inv := by rintro ⟨k, a⟩; simp
  right_inv := by rintro ⟨k, a⟩; simp

def batchOf (k l : Layer) : Batch :=
  if k = l then ⟨k.val % 11, Nat.mod_lt _ (by decide)⟩
  else ⟨(k.val + l.val) % 22 / 2, by omega⟩

lemma assigned {i : Ink n} {v w : Point n} (h : (path i).Adj v w) : i.1 = batchOf v.1 w.1 := by
  obtain ⟨j, c⟩ := i
  obtain ⟨k, a⟩ := v
  obtain ⟨l, b⟩ := w
  apply Fin.ext
  change j.val = (batchOf k l).val
  unfold batchOf
  split
  · rename_i he
    subst l
    have hn : a ≠ b := fun he => h.ne (Prod.ext rfl he)
    exact ((position_end j k).mpr (((internal_adj hn j c).mp h).imp And.left And.left)).symm
  · rename_i hne
    exact ((cross_adj hne j c a b).mp h).1.symm

lemma unique_relabeled [NeZero n] (hc : Nat.Coprime n 30) (r : Labels n)
    {v w : Point n} (hne : v ≠ w) :
    ∃! i : Ink n, (path i).Adj (relabel r i.1 v) (relabel r i.1 w) := by
  let j := batchOf v.1 w.1
  obtain ⟨i, hi, hu⟩ := unique_color hc (show relabel r j v ≠ relabel r j w
    from fun he => hne ((relabel r j).injective he))
  have hij := assigned hi
  change i.1 = j at hij
  refine ⟨i, ?_, ?_⟩
  · simpa only [hij]
  · intro l hl
    have hlj := assigned hl
    change l.1 = j at hlj
    apply hu
    simpa only [hlj] using hl

/-- A placement of all vertices of the 22 layers and all colors. The
subtype of layer vertices omits precisely the exceptional set X. -/
structure Frame (U : Finset V) (q n : ℕ) where
  layers : Finset V
  subset : layers ⊆ U
  coords : layers ≃ Point n
  inks : Fin q ≃ Ink n

variable {U : Finset V}

lemma frame_exists (hm : 0 < m) (hev : m % 2 = 0) (hq : q = 11 * m)
    (hu : 22 * m ≤ U.card) : Nonempty (Frame U q (m / 2)) := by
  haveI : NeZero (m / 2) := ⟨by omega⟩
  obtain ⟨L, hl, hsize⟩ := exists_subset_card_eq hu
  refine ⟨⟨L, hl, Fintype.equivOfCardEq ?_, Fintype.equivOfCardEq ?_⟩⟩
  · simp [Point, Label, Layer, ZMod.card, hsize]
    omega
  · simp [Ink, Label, Batch, ZMod.card]
    omega

variable [NeZero n]

lemma Frame.size (f : Frame U q n) : f.layers.card = 22 * (2 * n) := by
  simpa [Point, Label, Layer, ZMod.card] using Fintype.card_congr f.coords

lemma Frame.outside (f : Frame U q n) : (U \ f.layers).card + 22 * (2 * n) = U.card := by
  rw [← f.size]
  exact card_sdiff_add_card_eq_card f.subset

noncomputable def Frame.forest (f : Frame U q n) (r : Labels n) (i : Fin q) :
    SimpleGraph f.layers :=
  (path (f.inks i)).comap (f.coords.trans (relabel r (f.inks i).1))

theorem Frame.partition (f : Frame U q n) (hc : Nat.Coprime n 30) (r : Labels n) :
    Partitions ⊤ (f.forest r) ∧ ∀ i, (f.forest r i).Connected := by
  refine ⟨⟨fun i => (path_linear hc (f.inks i)).pullback
    (f.coords.trans (relabel r (f.inks i).1)).toEmbedding, fun _ => le_top, ?_⟩, ?_⟩
  · intro v w
    constructor
    · intro h
      have hn : f.coords v ≠ f.coords w := fun he => h.ne (f.coords.injective he)
      obtain ⟨i, hi, hu⟩ := unique_relabeled hc r hn
      refine ⟨f.inks.symm i, ?_, ?_⟩
      · simpa only [Frame.forest, SimpleGraph.comap_adj, Equiv.trans_apply, Equiv.apply_symm_apply]
      · intro j hj
        apply f.inks.injective
        rw [Equiv.apply_symm_apply]
        exact hu _ hj
    · rintro ⟨i, hi, _⟩
      exact hi.ne
  · intro i
    let e := (SimpleGraph.Iso.comap (f.coords.trans (relabel r (f.inks i).1))
      (path (f.inks i))).symm
    exact (path_connected hc _).map e.toHom e.surjective

end LinearArboricity.Dense.Template
