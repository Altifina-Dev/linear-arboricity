import LinearArboricity.ChoiceRatio
import LinearArboricity.ChoiceThin
import LinearArboricity.ReservationGraph

/-! Turning a state of each matching edge into heights of its two ends. -/

open scoped Classical
open Finset SimpleGraph Real

namespace LinearArboricity.Cycles.Ranks

open Sampling LocalLemma

universe u

variable {V : Type u} [Fintype V] {r : ℕ} {M G : SimpleGraph V} {x y : V}

def reverseBit (r : ℕ) : Equiv.Perm (State r) where
  toFun s := (s.1, !s.2)
  invFun s := (s.1, !s.2)
  left_inv := by intro s; simp
  right_inv := by intro s; simp

noncomputable def orient (M : SimpleGraph V) (x : V) (r : ℕ) : Equiv.Perm (State r) :=
  if x = (key M x).out.1 then Equiv.refl _ else reverseBit r

abbrev Draw (V : Type u) (r : ℕ) := Sym2 V → State r

noncomputable def state (M : SimpleGraph V) (z : Draw V r) (x : V) : State r :=
  orient M x r (z (key M x))

def take (M : SimpleGraph V) (z : Draw V r) (e : Sym2 V) : Prop :=
  Next (state M z e.out.1) (state M z e.out.2)

theorem take_pair (M : SimpleGraph V) (z : Draw V r) (x y : V) :
    take M z s(x, y) ↔ Next (state M z x) (state M z y) := by
  let e := s(x, y)
  have he : s(e.out.1, e.out.2) = s(x, y) := e.out_eq
  change Next (state M z e.out.1) (state M z e.out.2) ↔ _
  rcases Sym2.eq_iff.mp he with he | he
  · rw [he.1, he.2]
  · rw [he.1, he.2]
    exact next_symm

def restrict (M : SimpleGraph V) (z : Draw V r) (G : SimpleGraph V) : SimpleGraph V where
  Adj x y := G.Adj x y ∧ Next (state M z x) (state M z y)
  symm _ _ h := ⟨h.1.symm, next_symm.mp h.2⟩
  loopless _ h := h.1.ne rfl

theorem restrict_le (M : SimpleGraph V) (z : Draw V r) (G : SimpleGraph V) : restrict M z G ≤ G :=
  fun _ _ h ↦ h.1

theorem fixed_ascends (hm : ∀ x, M.degree x ≤ 1) (z : Draw V r) (h : M.Adj x y) :
    Ascends (fun v ↦ ht (state M z v)) 0 x y := by
  have he := key_of_adj hm h
  have ho : (key M x).out.1 = x ∨ (key M x).out.1 = y := by
    have hu := Sym2.out_fst_mem (key M x)
    exact Sym2.mem_iff.mp (show (key M x).out.1 ∈ s(x, y) from by
      rwa [← he])
  simp only [Ascends, state, orient, ← key_agree hm h]
  rcases ho with ho | ho <;> cases hz : z (key M x) with
  | mk i b =>
    cases b <;> simp [ho, h.ne, h.ne.symm, reverseBit, ht]

theorem key_ne (hm : ∀ x, M.degree x ≤ 1) (hx : x ∈ M.support)
    (hxy : x ≠ y) (hn : ¬ M.Adj x y) : key M x ≠ key M y := by
  intro he
  obtain ⟨z, hz⟩ := hx
  have hy := key_mem M y
  rw [← he, key_of_adj hm hz, Sym2.mem_iff] at hy
  exact hn ((hy.resolve_left hxy.symm).symm ▸ hz)

theorem restrict_count (M : SimpleGraph V) (z : Draw V r) (G : SimpleGraph V) :
    (restrict M z G).edgeFinset = G.edgeFinset.filter (take M z) := by
  ext e
  induction e using Sym2.inductionOn with
  | _ x y => simp [restrict, take_pair]

noncomputable local instance (priority := 2500) rankDec : DecidableEq (Sym2 V) :=
  fun _ _ ↦ Classical.propDecidable _

theorem take_mean (hm : ∀ x, M.degree x ≤ 1) (hr : 0 < r)
    (he : ∀ x y, G.Adj x y → x ∈ M.support ∧ y ∈ M.support ∧ ¬M.Adj x y)
    (e : Sym2 V) (he' : e ∈ G.edgeFinset) :
    mean (weight (fun _ : Sym2 V ↦ mass r))
      (fun z ↦ if take M z e then 1 else 0) = (1 - 1 / r) / (2 * r) := by
  have hadj : G.Adj e.out.1 e.out.2 := by
    have he'' : s(e.out.1, e.out.2) = e := e.out_eq
    exact show s(e.out.1, e.out.2) ∈ G.edgeSet from he''.symm ▸ mem_edgeFinset.mp he'
  have hg := he _ _ hadj
  exact mean_adjacent_states hr (key_ne hm hg.1 hadj.ne hg.2.2)
    (orient M e.out.1 r) (orient M e.out.2 r)

end LinearArboricity.Cycles.Ranks
