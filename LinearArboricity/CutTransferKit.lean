import LinearArboricity.CutTransferSwitches
import LinearArboricity.CutTransferWire
import LinearArboricity.CutTransferTurn

/-! A choice of the switches and of both endpoints on every track. -/

open Finset Equiv
open scoped Classical

namespace LinearArboricity.Cut.Router

open Zones Quad

variable {U : Type*} {E : U → U → Prop} {ζ t : ℝ} {T : Zone ζ → Finset U} {k : ℕ}

structure Kit (E : U → U → Prop) (T : Zone ζ → Finset U) (k : ℕ) where
  start : Fin (k+1) ≃ entry T
  stop : Fin (k+1) ≃ exit T
  boxes : Fin k → Finset U
  sep : ∀ i j, i ≠ j → Disjoint (boxes i) (boxes j)
  cell : ∀ i, Switch E (left T) (right T) (boxes i)

theorem kit [Fintype U] [Nonempty U] (a : Zones E ζ t T) (h : ArcHypotheses E ζ t)
    (hm : Mixing ζ) : ∃ k, Nonempty (Kit E T k) := by
  let m := widthAt (Fintype.card U) ζ 40
  have he : (entry T).card = m := a.size (.inr (.inr 0))
  have hx : (exit T).card = m := a.size (.inr (.inr 1))
  have hp : 0 < m := by
    have hh := (h.layer_fraction he.ge).1
    rw [he] at hh
    by_contra! hn
    simp [Nat.eq_zero_of_le_zero hn] at hh
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
  obtain ⟨B,hB,hd⟩ := a.cycles h hm (k := k) (by change k ≤ m; omega)
  have hc (i) : Nonempty (Switch E (left T) (right T) (B i)) := by
    obtain ⟨_,_,x,P,hc,ho⟩ := hB i
    exact make_switch (a.sep (.inr (.inl 0)) (.inr (.inl 1)) (by simp)) hc ho
  exact ⟨k, ⟨⟨Fintype.equivOfCardEq (by simp [he,hk]),
    Fintype.equivOfCardEq (by simp [hx,hk]),B,hd,fun i ↦ Classical.choice (hc i)⟩⟩⟩

namespace Kit

variable (d : Kit E T k)

abbrev dim (i : Fin k) := (d.cell i).size
abbrev Idx := Index d.dim
abbrev two (i : Fin k) : 2 ≤ d.dim i := (d.cell i).two

def input (i : Fin k) (j : Fin (d.dim i)) := (d.cell i).u (wrap (d.two i) (j.val+2))
def output (i : Fin k) (j : Fin (d.dim i)) := (d.cell i).v j

def source : d.Idx → U
  | .inl j => d.start j
  | .inr ⟨i,j⟩ => d.output i j

def port : d.Idx → U
  | .inl j => d.stop j
  | .inr ⟨i,j⟩ => d.input i j

def dest (j : d.Idx) : U := d.port (wire d.two j)

theorem input_inj (i : Fin k) : Function.Injective (d.input i) := by
  intro a b he
  have hh := congrArg Fin.val ((d.cell i).distinct he)
  change (a.val+2)%(d.dim i) = (b.val+2)%(d.dim i) at hh
  have ha := a.isLt
  have hb := b.isLt
  have hn := d.two i
  have aux (j : Fin (d.dim i)) :
      (j.val+2)%(d.dim i) = if j.val+2 < d.dim i then j.val+2 else j.val+2-d.dim i := by
    split
    · exact Nat.mod_eq_of_lt (by omega)
    rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
  rw [aux a,aux b] at hh
  apply Fin.ext
  split_ifs at hh <;> omega

theorem chosen (s : Fin k → Bool) (i : Fin k) (j : Fin (d.dim i)) :
    E (d.input i j) (d.output i (wrap (d.two i) (shift (s i) j.val))) := by
  unfold input output shift
  split
  · have hh := (d.cell i).shifted (wrap (d.two i) (j.val+1))
    have hj : cyclic (d.cell i).two ((wrap (d.two i) (j.val+1)).val+1) =
        wrap (d.two i) (j.val+2) := Fin.ext (Nat.mod_add_mod _ _ _)
    rwa [hj] at hh
  · exact (d.cell i).straight _

end Kit
end LinearArboricity.Cut.Router
