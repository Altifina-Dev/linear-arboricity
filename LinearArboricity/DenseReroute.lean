import LinearArboricity.DenseJobCounts

/-! Selection of colors for all erased edges belonging to H. Each of the
two strands used by a job was clean, and the final marked set is sparse. -/

open scoped Classical
open Finset

namespace LinearArboricity.Dense.Template

universe u

variable {V : Type u} [Fintype V] {U : Finset V} {q m n : ℕ} [NeZero n]
  {H : SimpleGraph V} {F : Fin q → SimpleGraph V}
  {T I : Fin q → Finset V} {μ δ : ℝ} {f : Frame U q n} {ω : Placement n}

structure RouteScale (m : ℕ) (μ δ : ℝ) : Prop where
  positive : 0 < μ
  small : δ ≤ 1 / 20
  wide : 2 ≤ δ * m
  gap : 150000 * μ ≤ δ ^ 2

lemma RouteScale.natural (h : RouteScale m μ δ) :
    ∃ t : ℕ, 0 < t ∧ (t : ℝ) ≤ δ * m ∧ 4664 * μ * m ≤ t ∧
      30316 * μ * m ^ 2 ≤ (t : ℝ) * t ∧ 2 * (t + 1 + 2 * t + 2 * t) < m := by
  let t := ⌊δ * m⌋₊
  have ht : (t : ℝ) ≤ δ * m := Nat.floor_le (by linarith only [h.wide])
  have hl : δ * m < (t : ℝ) + 1 := Nat.lt_floor_add_one _
  have hp : (0 : ℝ) < t := by linarith only [h.wide, hl]
  have hδ : 0 < δ := pos_of_mul_pos_left (by linarith only [h.wide] : 0 < δ * m)
    (Nat.cast_nonneg _)
  have he : δ ^ 2 ≤ δ := by nlinarith only [hδ, h.small]
  refine ⟨t, by exact_mod_cast hp, ht, ?_, ?_, ?_⟩
  · have hs : 150000 * μ ≤ δ := h.gap.trans he
    linarith only [mul_le_mul_of_nonneg_right hs (Nat.cast_nonneg m), h.wide, hl]
  · have hs : δ * m ≤ 2 * (t : ℝ) := by linarith only [h.wide, hl]
    have hn : 0 ≤ μ * (m : ℝ) ^ 2 := mul_nonneg h.positive.le (sq_nonneg _)
    linarith only [hn, mul_le_mul_of_nonneg_right h.gap (sq_nonneg (m : ℝ)),
      pow_le_pow_left₀ (by linarith only [h.wide] : 0 ≤ δ * m) hs 2]
  · have hh : 2 * ((t : ℝ) + 1 + 2 * t + 2 * t) < m := by
      linarith only [h.wide, ht, mul_le_mul_of_nonneg_right h.small (Nat.cast_nonneg m)]
    exact_mod_cast hh

structure Rerouted (H : SimpleGraph V) (f : Frame U q n) (T I : Fin q → Finset V)
    (F : Fin q → SimpleGraph V) (ω : Placement n) (m : ℕ) (μ δ : ℝ)
    (P : Finset (Cell n)) (g : Job n → Label n) : Prop where
  covers : forbidden H f T I F ω ⊆ P
  total : (P.card : ℝ) ≤ 30316 * μ * m ^ 2
  sparse : ∀ l, ((slice P l).card : ℝ) ≤ 4 * δ * m
  marks : ∀ e ∈ jobs H f T I F ω, ∀ b,
    entry (request ω e b) (g e) ∈ P \ forbidden H f T I F ω
  separate : ∀ e ∈ jobs H f T I F ω, ∀ e' ∈ jobs H f T I F ω, ∀ d d',
    entry (request ω e d) (g e) = entry (request ω e' d') (g e') → e = e'

theorem Balanced.reroute (hb : Balanced H f T I F m μ ω) (hw : m = 2 * n)
    (hs : RouteScale m μ δ) : ∃ P g, Rerouted H f T I F ω m μ δ P g := by
  let Q := forbidden H f T I F ω
  let B := jobs H f T I F ω
  obtain ⟨t, ht, hu, hl, he, ha⟩ := hs.natural
  have hc : (Q.card : ℝ) + 2 * B.card ≤ 30316 * μ * m ^ 2 := by
    unfold Q B
    linarith only [hb.total_marks hw, hb.total_jobs hw]
  have hQ (l) : (slice Q l).card ≤ t := by
    have hh := hb.forbidden_bound l
    change ((slice Q l).card : ℝ) ≤ _ at hh
    exact_mod_cast (show ((slice Q l).card : ℝ) ≤ t by
      linarith only [hh, hl, Nat.cast_nonneg (α := ℝ) t])
  have hr (l) : charge B (request ω) l ≤ t := by exact_mod_cast (hb.job_bound l).trans hl
  obtain ⟨P, g, hg⟩ := route_pairs (B := B) ht hQ (u := t) (by exact_mod_cast hc.trans he) hr (ha.trans_eq hw)
  refine ⟨P, g, hg.extends_marks, ?_, ?_, hg.chosen, hg.separate⟩
  · exact le_trans (by exact_mod_cast hg.total : (P.card : ℝ) ≤ Q.card + 2 * (B.card : ℝ)) hc
  · intro l
    have hh : (slice P l).card ≤ t + 1 + 2 * t :=
      (hg.cap l).trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ (hr l)) _)
    have hh' : ((slice P l).card : ℝ) ≤ t + 1 + 2 * (t : ℝ) := by exact_mod_cast hh
    linarith only [hh', hs.wide, hu]

variable {P : Finset (Cell n)} {g : Job n → Label n}

lemma Rerouted.clean (h : Rerouted H f T I F ω m μ δ P g)
    {e : Job n} (he : e ∈ jobs H f T I F ω) (b : Bool) :
    Clean H f T I F ω (target e.1) (g e) (axis false (request ω e b) (g e)) :=
  clean_of_available (mem_sdiff.mp (h.marks e he b)).2 _

noncomputable def replacement (f : Frame U q n) (ω : Placement n)
    (g : Job n → Label n) (e : Job n) : Fin q :=
  f.paint ω (target e.1) (g e)

omit [Fintype V] [NeZero n] in
lemma replacement_ne (f : Frame U q n) (ω : Placement n) (g : Job n → Label n) (e : Job n) :
    replacement f ω g e ≠ original f ω e := by
  intro he
  have hh := congrArg (f.placed ω).inks he
  rw [replacement, original, f.placed_paint, f.placed_paint] at hh
  exact target_ne _ (congrArg Prod.fst hh)

lemma Rerouted.ordinary (h : Rerouted H f T I F ω m μ δ P g)
    {e : Job n} (he : e ∈ jobs H f T I F ω) (b : Bool) :
    endVertex f ω e b ∉ special U (U \ f.layers) T I F (replacement f ω g e) := by
  let k := (order (target e.1)).symm e.1
  have hk : layer (target e.1) k = e.1 := (order (target e.1)).apply_symm_apply _
  have hh := (h.clean he b).1 k
  have hx : tag (parity k) (g e) (axis false (request ω e b) (g e)) = (request ω e b).2 :=
    tag_entry _ _ _
  simpa only [hk, hx, request_vertex] using hh

end LinearArboricity.Dense.Template
