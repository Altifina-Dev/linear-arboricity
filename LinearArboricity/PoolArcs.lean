import LinearArboricity.PoolDraw
import LinearArboricity.PoolBall

/-! Pool assignments are independent labels on unordered edges. Counting
oriented edges between vertex sets covers all four tests of §8.4. -/

open Finset SimpleGraph
open scoped Classical

namespace LinearArboricity.Pool

open Body

universe u

variable {V : Type u} [Fintype V] {I : Type*}

def select (G : SimpleGraph V) (x : Sym2 V → I) (i : I) : SimpleGraph V where
  Adj u v := G.Adj u v ∧ x s(u,v) = i
  symm _ _ h := ⟨h.1.symm, by rw [Sym2.eq_swap]; exact h.2⟩
  loopless _ h := h.1.ne rfl

noncomputable def arcs (G : SimpleGraph V) (X Y : Finset V) :=
  (X ×ˢ Y).filter fun a => G.Adj a.2 a.1

def key (a : V × V) := s(a.2,a.1)

noncomputable def coeff (G : SimpleGraph V) (X Y : Finset V) (e : Sym2 V) : ℝ :=
  ((arcs G X Y).filter fun a => key a = e).card

lemma card_arcs (G : SimpleGraph V) (X Y : Finset V) :
    (arcs G X Y).card = between G X Y := by
  unfold between arcs
  simp_rw [degIn_as_sum]
  refine Eq.trans ?_ (sum_product X Y (f := fun a : V × V => if G.Adj a.2 a.1 then 1 else 0))
  rw [← sum_filter]
  simp

omit [Fintype V] in
lemma coeff_bound (G : SimpleGraph V) (X Y : Finset V) (e : Sym2 V) :
    0 ≤ coeff G X Y e ∧ coeff G X Y e ≤ 4 := by
  obtain ⟨x, y, rfl⟩ : ∃ x y, e = s(x,y) := Sym2.inductionOn e fun x y => ⟨x,y,rfl⟩
  have hs : ((arcs G X Y).filter fun a => key a = s(x,y)) ⊆ {(y,x), (x,y)} := by
    rintro ⟨u,v⟩ hv
    have hh := Sym2.eq_iff.mp (mem_filter.mp hv).2
    simp only [mem_insert, mem_singleton, Prod.mk.injEq]
    exact hh.imp And.symm And.symm
  have hc := (card_le_card hs).trans (card_insert_le _ _)
  rw [card_singleton] at hc
  exact ⟨Nat.cast_nonneg _, (Nat.cast_le.mpr hc).trans (by norm_num)⟩

lemma coeff_sum (G : SimpleGraph V) (X Y : Finset V) :
    ∑ e, coeff G X Y e = between G X Y := by
  unfold coeff
  rw [← Nat.cast_sum, ← card_arcs]
  exact_mod_cast (show ∑ e, ((arcs G X Y).filter fun a => key a = e).card =
    (arcs G X Y).card by simpa using sum_card_fiberwise_eq_card_filter (arcs G X Y) univ key)

lemma draw_eq (G : SimpleGraph V) (X Y : Finset V) (x : Sym2 V → I) (i : I) :
    draw (coeff G X Y) i x = between (select G x i) X Y := by
  rw [← coeff_sum, draw]
  refine sum_congr rfl fun e _ => ?_
  unfold coeff
  have hh : ((arcs (select G x i) X Y).filter fun a => key a = e) =
      if x e = i then ((arcs G X Y).filter fun a => key a = e) else ∅ := by
    ext a
    by_cases he : key a = e
    · have h : x s(a.2,a.1) = x e := congrArg x he
      by_cases hi : x e = i <;> simp [arcs, select, he, h, hi]
    · by_cases hi : x e = i <;> simp [he, hi]
  rw [hh]
  split <;> simp

lemma between_singleton (G : SimpleGraph V) (v : V) (U : Finset V) :
    between G {v} U = degIn G U v := by simp [between]

lemma between_univ (G : SimpleGraph V) (v : V) :
    between G {v} univ = G.degree v := by simp [between, degIn]

lemma between_le (G : SimpleGraph V) (X Y : Finset V) :
    between G X Y ≤ X.card * Y.card := by
  rw [← card_arcs]
  exact (card_le_card (filter_subset _ _)).trans (card_product _ _).le

end LinearArboricity.Pool
