import LinearArboricity.DenseThrough

/-! Choose all auxiliary colors and reserve the new strands through the
request vertices. The same enlarged mark set is used for all 11 batches. -/

open scoped Classical
open Finset

namespace LinearArboricity.Dense.Template

universe u

variable {V : Type u} [Fintype V] {U : Finset V} {q m n : ℕ} [NeZero n] {H : SimpleGraph V}
  {F L : Fin q → SimpleGraph V} {T I : Fin q → Finset V} {μ δ : ℝ}
  {f : Frame U q n} {ω : Placement n} {P Q : Finset (Cell n)} {g : Job n → Label n}
  {r : Fin q → V → ℕ} {B : Book L r} {b : Requests L r → Batch}
  {a : Requests L r → Label n}

lemma RouteScale.auxiliary (h : RouteScale m μ δ) (hd : δ ≤ 1 / 100) :
    ∃ t : ℕ, 0 < t ∧ (t : ℝ) ≤ 5 * δ * m ∧ 4 * δ * m ≤ t ∧
      2258344 * μ * m ≤ t ∧ 440924 * μ * m ^ 2 ≤ (t : ℝ) * t ∧
      2 * (t + 1 + 2 * t + 2 * t) < m := by
  let t := ⌊5 * δ * m⌋₊
  have ht : (t : ℝ) ≤ 5 * δ * m := Nat.floor_le (by linarith only [h.wide])
  have hl : 5 * δ * m < (t : ℝ) + 1 := Nat.lt_floor_add_one _
  have hp : (0 : ℝ) < t := by linarith only [h.wide, hl]
  have hδ : 0 < δ := pos_of_mul_pos_left (by linarith only [h.wide] : 0 < δ * m)
    (Nat.cast_nonneg _)
  have he : δ ^ 2 ≤ δ / 100 := by nlinarith only [hδ, hd]
  have hg : 4 * δ * m ≤ (t : ℝ) := by linarith only [h.wide, hl]
  refine ⟨t, by exact_mod_cast hp, ht, hg, ?_, ?_, ?_⟩
  · have hs : 150000 * μ ≤ δ / 100 := h.gap.trans he
    linarith only [mul_le_mul_of_nonneg_right hs (Nat.cast_nonneg m), hg, h.wide]
  · have hn : 0 ≤ μ * (m : ℝ) ^ 2 := mul_nonneg h.positive.le (sq_nonneg _)
    linarith only [hn, mul_le_mul_of_nonneg_right h.gap (sq_nonneg (m : ℝ)),
      pow_le_pow_left₀ (by linarith only [h.wide] : 0 ≤ 4 * δ * m) hg 2]
  · have hh : 2 * ((t : ℝ) + 1 + 2 * t + 2 * t) < m := by
      linarith only [h.wide, ht, mul_le_mul_of_nonneg_right hd (Nat.cast_nonneg m)]
    exact_mod_cast hh

noncomputable def auxCell (f : Frame U q n) (ω : Placement n)
    (b : Requests L r → Batch) (a : Requests L r → Label n) (e : Requests L r) : Cell n :=
  entry (through f ω (b e) e.1) (a e)

noncomputable def auxColor (f : Frame U q n) (ω : Placement n)
    (b : Requests L r → Batch) (a : Requests L r → Label n) (e : Requests L r) : Fin q :=
  f.paint ω (b e) (a e)

structure Chosen (f : Frame U q n) (ω : Placement n) (P Q : Finset (Cell n))
    (b : Requests L r → Batch) (a : Requests L r → Label n) (m : ℕ) (μ δ : ℝ) : Prop where
  extends_marks : P ⊆ Q
  total : (Q.card : ℝ) ≤ 440924 * μ * m ^ 2
  sparse : ∀ l, ((slice Q l).card : ℝ) ≤ 16 * δ * m
  fresh : ∀ e, auxCell f ω b a e ∈ Q \ P
  separate : Function.Injective (auxCell f ω b a)

lemma Bounded.choose_aux (h : Bounded f B m μ δ) (hl : Located f L r)
    (hr : Rerouted H f T I F ω m μ δ P g) (hs : RouteScale m μ δ) (hd : δ ≤ 1 / 100)
    (hw : m = 2 * n) (b : Requests L r → Batch) :
    ∃ Q a, Chosen f ω P Q b a m μ δ := by
  obtain ⟨t, ht, hu, hg, hc, he, ha⟩ := hs.auxiliary hd
  have hp (l) : (slice P l).card ≤ t := by exact_mod_cast (hr.sparse l).trans hg
  have hb (l) : charge univ (auxiliaryLine f ω b) l ≤ t := by
    exact_mod_cast (h.auxiliary_charge hl hs.positive ω b l).trans hc
  have hh : (P.card : ℝ) + 2 * (univ : Finset (Requests L r)).card ≤ 440924 * μ * m ^ 2 := by
    rw [card_univ]
    linarith only [h.total, hr.total]
  obtain ⟨Q, a, hQ⟩ := route_pairs (B := univ) (r := auxiliaryLine f ω b) ht hp
    (u := t) (by exact_mod_cast hh.trans he) hb (ha.trans_eq hw)
  refine ⟨Q, a, hQ.extends_marks, ?_, ?_,
    fun e => hQ.chosen e (mem_univ _) false,
    fun e e' he => hQ.separate e (mem_univ _) e' (mem_univ _) false false he⟩
  · exact le_trans (by exact_mod_cast hQ.total : (Q.card : ℝ) ≤
      P.card + 2 * ((univ : Finset (Requests L r)).card : ℝ)) hh
  · intro l
    have hh' : (slice Q l).card ≤ t + 1 + 2 * t :=
      (hQ.cap l).trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ (hb l)) _)
    have hh'' : ((slice Q l).card : ℝ) ≤ t + 1 + 2 * (t : ℝ) := by exact_mod_cast hh'
    linarith only [hh'', hs.wide, hu]

omit [NeZero n] in
lemma Chosen.load (h : Chosen f ω P Q b a m μ δ) (i : Fin q) :
    ((univ.filter fun e => auxColor f ω b a e = i).card : ℝ) ≤ 16 * δ * m := by
  obtain ⟨j, c, rfl⟩ := paint_exists f ω i
  refine le_trans ?_ (h.sparse (none, c))
  norm_cast
  refine card_le_card_of_injOn _ ?_ h.separate.injOn
  intro e he
  have heq : a e = c := (paint_inj (mem_filter.mp he).2).2
  exact mem_filter.mpr ⟨(mem_sdiff.mp (h.fresh e)).1, heq⟩

end LinearArboricity.Dense.Template
