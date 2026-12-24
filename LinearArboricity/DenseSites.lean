import LinearArboricity.DenseCornerLoad

/-! Reserve the vertices of all auxiliary triples in layer zero. -/

open scoped Classical
open Finset

namespace LinearArboricity.Dense.Template

universe u

variable {V : Type u} [Fintype V] {U : Finset V} {q m n : ℕ} [NeZero n]
    {L : Fin q → SimpleGraph V} {r : Fin q → V → ℕ} {f : Frame U q n}
    {B : Book L r} {μ δ : ℝ} {ω : Placement n} {P : Finset (Cell n)}

lemma RouteScale.triples (h : RouteScale m μ δ) (hd : δ ≤ 1 / 50000) :
    ∃ t w : ℕ, 0 < t ∧ (t : ℝ) ≤ 20 * δ * m ∧ 16 * δ * m ≤ t ∧
      2016 * δ * m ≤ w ∧ (w : ℝ) ≤ 2017 * δ * m ∧
      2904572 * μ * m ^ 2 ≤ (t : ℝ) * t ∧ 3 * (t + 2 + 3 * w + 2 * t) < m := by
  let t := ⌊20 * δ * m⌋₊
  let w := ⌊2017 * δ * m⌋₊
  have ht : (t : ℝ) ≤ 20 * δ * m := Nat.floor_le (by linarith only [h.wide])
  have hw : (w : ℝ) ≤ 2017 * δ * m := Nat.floor_le (by linarith only [h.wide])
  have hl : 20 * δ * m < (t : ℝ) + 1 := Nat.lt_floor_add_one _
  have hl' : 2017 * δ * m < (w : ℝ) + 1 := Nat.lt_floor_add_one _
  have hp : (0 : ℝ) < t := by linarith only [h.wide, hl]
  have hg : 16 * δ * m ≤ (t : ℝ) := by linarith only [h.wide, hl]
  refine ⟨t, w, by exact_mod_cast hp, ht, hg, by linarith only [hl', h.wide], hw, ?_, ?_⟩
  · have hn : 0 ≤ μ * (m : ℝ) ^ 2 := mul_nonneg h.positive.le (sq_nonneg _)
    linarith only [hn, mul_le_mul_of_nonneg_right h.gap (sq_nonneg (m : ℝ)),
      pow_le_pow_left₀ (by linarith only [h.wide] : 0 ≤ 16 * δ * m) hg 2]
  · have hh : 3 * ((t : ℝ) + 2 + 3 * w + 2 * t) < m := by
      linarith only [h.wide, ht, hw, mul_le_mul_of_nonneg_right hd (Nat.cast_nonneg m)]
    exact_mod_cast hh

structure Sites (D : Plan f ω P B m μ δ) (Q : Finset (Cell n))
    (z : Triple (Requests L r) → Label n) : Prop where
  extends_marks : D.marks ⊆ Q
  total : (Q.card : ℝ) ≤ 2904572 * μ * m ^ 2
  sparse : ∀ l, ((slice Q l).card : ℝ) ≤ 6072 * δ * m
  fresh : ∀ e ∈ D.triples, ∀ i ∈ D.corners e, reserved ω (z e) i ∈ Q \ D.marks
  separate : ∀ e ∈ D.triples, ∀ e' ∈ D.triples, ∀ i ∈ D.corners e, ∀ j ∈ D.corners e',
    reserved ω (z e) i = reserved ω (z e') j → e = e'

theorem Plan.sites (D : Plan f ω P B m μ δ) (hb : Bounded f B m μ δ)
    (hs : RouteScale m μ δ) (hd : δ ≤ 1 / 50000) (hw : m = 2 * n) :
    ∃ Q z, Sites D Q z := by
  obtain ⟨t, w, ht, hu, hg, hc, hw', he, ha⟩ := hs.triples hd
  have hp (l) : (slice D.marks l).card ≤ t := by exact_mod_cast (D.chosen.sparse l).trans hg
  have hh (l) : fixedCount D.triples D.corners l ≤ w := by
    exact_mod_cast (D.corner_load hb l).trans hc
  have ht' : (D.triples.card : ℝ) ≤ 4 * Fintype.card (Requests L r) := by
    exact_mod_cast D.total_triples
  have hm : (D.marks.card : ℝ) + 3 * D.triples.card ≤ 2904572 * μ * m ^ 2 := by
    linarith only [hb.total, D.chosen.total, ht']
  obtain ⟨Q, z, hz⟩ := reserve_triples (B := D.triples) (R := D.corners) ω ht hp
    (u := t) (by exact_mod_cast hm.trans he) hh (fun e h => (D.corners_card e h).le)
    (ha.trans_eq hw)
  refine ⟨Q, z, hz.extends_marks, ?_, ?_, hz.chosen, hz.separate⟩
  · exact le_trans (by exact_mod_cast hz.total : (Q.card : ℝ) ≤
      D.marks.card + 3 * (D.triples.card : ℝ)) hm
  · intro l
    have hh' : (slice Q l).card ≤ t + 2 + 3 * w :=
      (hz.cap l).trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ (hh l)) _)
    have hh'' : ((slice Q l).card : ℝ) ≤ t + 2 + 3 * (w : ℝ) := by exact_mod_cast hh'
    linarith only [hh'', hs.wide, hu, hw']

omit [Fintype V] [NeZero n] in
lemma reserved_strand (f : Frame U q n) (ω : Placement n) (i : Ink n) (z : Label n) :
    strand f ω i.1 i.2 (rowAt ω i z) ((order i.1).symm 0) = f.place 0 z := by
  let k := (order i.1).symm 0
  have hk : layer i.1 k = 0 := (order i.1).apply_symm_apply _
  have hx : tag (parity k) i.2 (rowAt ω i z) = (ω (i.1, some 0)).symm z := by
    by_cases h : k.val % 2 = 0
    · simp [tag, parity, rowAt, toRow, show ((order i.1).symm 0).val % 2 = 0 from h, k]
    · simp [tag, parity, rowAt, toRow, show ((order i.1).symm 0).val % 2 ≠ 0 from h, k]
  change strand _ _ _ _ _ k = _
  rw [strand, hk, hx, Frame.vertex, Equiv.apply_symm_apply]

end LinearArboricity.Dense.Template
