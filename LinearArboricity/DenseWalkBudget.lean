import LinearArboricity.DenseInkLoad

/-! Numerical margins for the switch counting rule. The estimates allow
all 231 batch-step pairs for every initially occupied cell and up to
66 operations for every replacement request. -/

open scoped Classical
open Finset

namespace LinearArboricity.Dense.Template

open Polygon

universe u

variable {V : Type u} [Fintype V] {U : Finset V} {q m n : ℕ}
    {L : Fin q → SimpleGraph V} {r : Fin q → V → ℕ} {f : Frame U q n}
    {B : Book L r} {μ δ : ℝ} {ω : Placement n} {P Q : Finset (Cell n)}

lemma RouteScale.walks (h : RouteScale m μ δ) (hd : δ ≤ 1 / 100000000000000) :
    ∃ t d : ℕ, 0 < t ∧ (t : ℝ) ≤ 7000 * δ * m ∧ 6072 * δ * m ≤ t ∧
      9199872 * δ * m ≤ d ∧ (d : ℝ) ≤ 10000000 * δ * m ∧
      30728384720 * μ * m ^ 2 ≤ (t : ℝ) * t ∧
      50 * (WalkMarks.load t d + 2 * t) < m := by
  let t := ⌊7000 * δ * m⌋₊
  let d := ⌊10000000 * δ * m⌋₊
  have ht : (t : ℝ) ≤ 7000 * δ * m := Nat.floor_le (by linarith only [h.wide])
  have hw : (d : ℝ) ≤ 10000000 * δ * m := Nat.floor_le (by linarith only [h.wide])
  have hl : 7000 * δ * m < (t : ℝ) + 1 := Nat.lt_floor_add_one _
  have hl' : 10000000 * δ * m < (d : ℝ) + 1 := Nat.lt_floor_add_one _
  have hp : (0 : ℝ) < t := by linarith only [h.wide, hl]
  have hg : 6072 * δ * m ≤ (t : ℝ) := by linarith only [h.wide, hl]
  refine ⟨t, d, by exact_mod_cast hp, ht, hg, by linarith only [hl', h.wide], hw, ?_, ?_⟩
  · have hn : 0 ≤ μ * (m : ℝ) ^ 2 := mul_nonneg h.positive.le (sq_nonneg _)
    linarith only [hn, mul_le_mul_of_nonneg_right h.gap (sq_nonneg (m : ℝ)),
      pow_le_pow_left₀ (by linarith only [h.wide] : 0 ≤ 6072 * δ * m) hg 2]
  · have hh : 50 * ((WalkMarks.load t d : ℝ) + 2 * t) < m := by
      unfold WalkMarks.load
      push_cast
      linarith only [h.wide, ht, hw, mul_le_mul_of_nonneg_right hd (Nat.cast_nonneg m)]
    exact_mod_cast hh

structure WalkBudget (Q : Finset (Cell n)) (m t d k : ℕ) : Prop where
  positive : 0 < t
  initial : ∀ l, (slice Q l).card ≤ t
  total : Q.card + 11 * k ≤ t * t
  margin : 50 * (WalkMarks.load t d + 2 * t) < m

lemma WalkBudget.capacity {M : WalkMarks n} {t d k b : ℕ} {u : Line n → ℕ}
    (h : WalkBudget Q m t d k) (hm : WalkMarks.Bounds Q t b u M)
    (hb : b ≤ k) (hu : ∀ l, u l ≤ d) :
    Capacity M.all t t (WalkMarks.load t d) :=
  hm.capacity h.initial h.positive
    ((Nat.add_le_add_left (Nat.mul_le_mul_left _ hb) _).trans h.total) hu

variable {D : Plan f ω P B m μ δ} {z : Triple (Requests L r) → Label n}

def walkOps (Q : Finset (Cell n)) {E : Type*} (A : Finset E) := 231 * Q.card + 66 * A.card

theorem Sites.walk_budget (h : Sites D Q z) (R : Rotor D.polygons)
    (hb : Bounded f B m μ δ) (hs : RouteScale m μ δ) (hd : δ ≤ 1 / 100000000000000) :
    ∃ t d, WalkBudget Q m t d (walkOps Q (arrows D.polygons)) ∧
      (t : ℝ) ≤ 7000 * δ * m ∧ (d : ℝ) ≤ 10000000 * δ * m ∧
      ∀ c, 66 * (D.walkUses R z c).card ≤ d := by
  obtain ⟨t, d, ht, hu, hg, hc, hw, he, ha⟩ := hs.walks hd
  refine ⟨t, d, ⟨ht, fun l => by exact_mod_cast (h.sparse l).trans hg, ?_, ha⟩, hu, hw, ?_⟩
  · have hh : (Q.card : ℝ) + 11 * (231 * (Q.card : ℝ) +
        66 * (arrows D.polygons).card) ≤ (t : ℝ) * t := by
      linarith only [he, h.total, Plan.arrow_count h R hb]
    unfold walkOps
    exact_mod_cast hh
  · intro c
    have hh : 66 * ((D.walkUses R z c).card : ℝ) ≤ d := by
      linarith only [hc, D.walk_load R z h hb c]
    exact_mod_cast hh

end LinearArboricity.Dense.Template
