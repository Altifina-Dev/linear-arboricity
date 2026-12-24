import LinearArboricity.ScalarTopics

/-! Both matrices of each expander on one level. -/

open Finset SimpleGraph Real
open scoped Classical

namespace LinearArboricity.Fragments
open TagTest Body Scale Payment

universe u

variable {W V J I : Type u} [Fintype W] [Fintype V] [Fintype J] [Fintype I]
    {E : Type*} {T : J → I → V → Finset E} {name : E → W} {cap : J → ℝ}
    {d K : ℕ} {D : J → Task V K} {q t k N : ℝ}

noncomputable def panelSide (D : Task V K) (a : Bool) :=
  if a then D.A else D.B

noncomputable def matrix (D : Task V K) (d : ℕ) (t : ℝ) (a : Bool) :=
  Cut.array D.Q (panelSide D a) (panelSide D (!a)) (share d D.J) t

def MatrixOK (D : J → Task V K) (d : ℕ) (t k : ℝ)
    (T : J → I → V → Finset E) (name : E → W) (bit : E → Bool) (x : W → Bool) :=
  ∀ j i a, Cut.Tests (matrix (D j) d t a) (L3 d ^ 9) t (Cut.testRange (D j).J d t)
    (fun v => TagTest.inc (co T name bit j i) k x v.val)

theorem Law.all_matrices (h : Law T name k K cap N) (bit : E → Bool)
    (hd : Pool.Large d) (z : Regime k K d (L4 d) N cap)
    (hi : Fintype.card I ≤ d) (ht : L4 d^10/2 ≤ t)
    (hc : ∀ j, cap j ≤ L2 d ^ 600 + 2)
    (hm : ∀ j a, Cut.Bounds (matrix (D j) d t a) (L3 d ^ 9) t) :
    Checked d (MatrixOK D d t k T name bit) := by
  let L := Σ _j : J, I × Bool
  let Y (l : L) := panelSide (D l.1) l.2.2
  let Z (l : L) := panelSide (D l.1) (!l.2.2)
  let M (l : L) := matrix (D l.1) d t l.2.2
  have hh : (Fintype.card (I × Bool) : ℝ) ≤ width (L4 d) := by
    have hu : (2:ℝ) ≤ L2 d ^ 2000 :=
      (show (2:ℝ) ≤ 16 by norm_num).trans (hd.regular.scale.trans
        (le_self_pow₀ hd.regular.one (by decide)))
    have he : 2 ≤ d := by exact_mod_cast hd.four.trans (scale_range hd).high
    refine le_trans ?_ (scale_width hd (n := 2) (by exact_mod_cast hu))
    rw [Fintype.card_prod,Fintype.card_bool,← Nat.cast_pow,sq]
    exact Nat.cast_le.mpr (Nat.mul_le_mul (hi.trans hd.dom) (he.trans hd.dom))
  obtain ⟨hr,hr',ht'⟩ := cut_scale hd ht
  have ha := h.panels_ok (L := L) (A := Y) (U := fun l => ↥(Z l)) (B := M) bit z
    (fun l => l.2.1) (rows_of_sigma (F := fun _ : J => I × Bool) (fun _ => hh))
    (fun l => Cut.testRange (D l.1).J d t) (fun l => hm l.1 l.2.2)
    hr (fun j => (hc j).trans (cap_scale hd).1) ht' hr'
  obtain ⟨A,f,Y',X',y,c,c',e,t',o,p,r⟩ := ha
  exact ⟨A,f,Y',X',y,c,c',e,t',o,p,fun x h' j i a => r x h' ⟨j,i,a⟩⟩

end LinearArboricity.Fragments
