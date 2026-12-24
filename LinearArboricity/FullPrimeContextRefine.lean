import LinearArboricity.FullPrimeContextLast

/-! Explicit parentage in Proposition 9.12. Every color has a parent
of cost two and inherits its sockets. A single set of clean edges
is transferred from the whole level. -/

open Finset SimpleGraph Real
open scoped Classical

namespace LinearArboricity.Payment.Prime.Marked

open Separation Terminal Sockets

universe u

variable {V : Type u} [Fintype V] {I : Type u} [Fintype I] {d p k r l m n z : ℕ}
    {G H L M T U : SimpleGraph V} {X Y W Z : Finset V}
    {A : Finset (Finset V)} {a : V → V → ℕ}
    {μ : I → V → ℝ} {N : I → ℝ} {K η s : ℝ} {i : Fin 3}
    {J : Type u} [Fintype J] {F D E : J → SimpleGraph V} {f : J → V → Fin 3}

variable {σ : Spec V} {S : Bag V} {P : J → Bag V}

open Transfer Protect Sequence Waiting

def Refined (G H L M : SimpleGraph V) (X : Finset V) (A : Finset (Finset V))
    (μ : I → V → ℝ) (N : I → ℝ) (s : ℝ) (T U : SimpleGraph V)
    (Y : Finset V) (F : J → SimpleGraph V) (σ : Spec V) (P : J → Bag V) (p : ℕ) :=
  ∃ (B : Finset ↥(clean F Y)) (C : J → Bool → SimpleGraph V) (R : J → Bool → Bag V),
    Books G H L M X A μ N (s+2/log (↑(p+2:ℕ):ℝ)^3)
      (enlarge T U B) (remain U B) (Y ∪ blocked U B) (fun j : J × Bool => C j.1 j.2) ∧
    ∀ j, Distribution (P j) (R j) ∧ Reserve σ (R j) (C j) 1 ∧
      Free.Children (F j \ Transfer.moved B) (Free.target p) (C j) ∧
      ∀ i, Windows (C j i) (survives G.edgeFinset (Y ∪ blocked U B)) (Free.window p) 10

noncomputable local instance (priority := 2500) terminalAdj (D : SimpleGraph V) :
    DecidableRel D.Adj := fun _ _ => Classical.propDecidable _

theorem refine_groups (h : Context G H L M X A μ N d (p+2) k η a)
    (hd : Transfer.Large 6 d)
    (h0 : Transfer.Large 6 p) (hp : Transfer.Large r (p+2)) (hr : r0*12+1 ≤ r)
    (b : Books G H L M X A μ N s T U Y F)
    (hR : Reserve σ P F 2)
    (hw0 : ∀ j, Windows (F j) (clean F Y) (Free.window p) 5)
    (hg : ∀ j, Directions.Girth (F j) (Free.girth (p+2)))
    (hw : ∀ j, Windows (F j) (clean F Y) (Free.window (p+2)) 5) :
    Refined G H L M X A μ N s T U Y F σ P p := by
  have hf (j v) : (F j).degree v ≤ 4 := (Nat.le_add_right _ _).trans ((hR j).2 v)
  have he := b.available h
  have hm := h.promote hp ((by decide : 6 ≤ r0*12+1).trans hr)
  obtain ⟨B,C,hb,_,hμ,ho,_,_,hball,_,hc',_⟩ :=
    Free.terminal_prime hd h.scale h.previous hp hr b.receiver he hm
      (fun j => (b.sub j).trans h.ranks.sub) hg hf (b.unique_in h) hw
  have hw' (j i) : Windows (C j i) (survives (clean F Y) (blocked U B)) (Free.window p) 10 := by
    have hu : C j i ≤ F j := ((hc' j).sub i).trans sdiff_le
    exact ((hw0 j).subset hu).after (hu.trans ((b.sub j).trans h.ranks.sub))
      (Free.window_le h0).1 hball
  have ha : log p ≤ log (↑(p+2:ℕ):ℝ) :=
    Real.log_le_log h0.cover.pos (Nat.cast_le.mpr (by omega))
  have htarget : Free.target p ≤ Free.target (p+2) := Nat.ceil_mono
    (mul_le_mul (Nat.cast_le.mpr (by omega)) (pow_le_pow_left₀ h0.pos.le ha 10)
      (by positivity) (Nat.cast_nonneg _))
  have b' := b.add_level h he (clean_mem F Y) hb hμ ho (C := C) (fun j => two_counts (hc' j))
  choose R hR' hS' using fun j => fill_two (n := 1) (H := F j \ Transfer.moved B)
    (C := C j) (hR j).1
    (fun x => (Nat.add_le_add_right (degree_le_of_le sdiff_le) _).trans ((hR j).2 x))
    (hc' j).degree (two_counts (hc' j))
  refine ⟨B,C,R,b',fun j => ⟨hR' j,hS' j,⟨(hc' j).cover,(hc' j).disjoint,(hc' j).degree,
    fun i v q hq => htarget.trans_lt ((hc' j).girth i v q hq)⟩,fun i => ?_⟩⟩
  refine win_mono (hw' j i) ?_
  intro e ha
  obtain ⟨ha,hx⟩ := mem_survives.mp ha
  exact mem_survives.mpr ⟨mem_edgeFinset.mpr (he.sub _ ha),fun v hv hh =>
    (mem_union.mp hh).elim ((mem_survives.mp ha).2 v hv) (hx v hv)⟩

end LinearArboricity.Payment.Prime.Marked
