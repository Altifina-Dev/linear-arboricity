import LinearArboricity.DenseAuxBatch

/-! Charges when an auxiliary color is chosen in its prescribed batch.
A fixed row or column can come from at most 11 × 22 vertices. -/

open scoped Classical
open Finset

namespace LinearArboricity.Dense.Template

universe u

variable {V : Type u} [Fintype V] {U : Finset V} {q m n : ℕ} [NeZero n] {H : SimpleGraph V}
  {F L : Fin q → SimpleGraph V} {T I : Fin q → Finset V} {p : Fin q → V → V} {μ δ : ℝ}
  {f : Frame U q n} {ω : Placement n} {P : Finset (Cell n)} {g : Job n → Label n}
  {x : V} {i : Fin q} {r : Fin q → V → ℕ} {B : Book L r}

noncomputable def site (f : Frame U q n) (x : V) : Layer :=
  if hx : x ∈ f.layers then (f.coords ⟨x, hx⟩).1 else 0

noncomputable def through (f : Frame U q n) (ω : Placement n) (j : Batch) (x : V) : Line n :=
  (some (direction (site f x) j),
    if hx : x ∈ f.layers then (ω (j, some (site f x))).symm (f.coords ⟨x, hx⟩).2
    else (false, 0))

omit [NeZero n] [Fintype V] in
lemma through_vertex (hx : x ∈ f.layers) (ω : Placement n) (j : Batch) :
    f.vertex ω j (site f x) (through f ω j x).2 = x := by
  simp only [Frame.vertex, through, dif_pos hx, Equiv.apply_symm_apply, site]
  exact congrArg Subtype.val (f.coords.symm_apply_apply ⟨x, hx⟩)

omit [NeZero n] [Fintype V] in
lemma through_strand (hx : x ∈ f.layers) (ω : Placement n) (j : Batch) (c : Label n) :
    strand f ω j c (axis false (through f ω j x) c) ((order j).symm (site f x)) = x := by
  have hh : tag (parity ((order j).symm (site f x))) c (axis false (through f ω j x) c) =
      (through f ω j x).2 := tag_entry _ _ _
  rw [strand, hh]
  change f.vertex _ _ (order j ((order j).symm _)) _ = _
  rw [Equiv.apply_symm_apply, through_vertex hx]

def Located (f : Frame U q n) (L : Fin q → SimpleGraph V) (r : Fin q → V → ℕ) : Prop :=
  ∀ e : Requests L r, e.1 ∈ f.layers

omit [NeZero n] in
lemma located (H : SimpleGraph V) (f : Frame U q n) (ω : Placement n) (r : Fin q → V → ℕ) :
    Located f (strips H f ω) r := by
  intro e
  have h := source_excess e
  obtain ⟨y, hy⟩ := ((strips H f ω (source e)).degree_pos_iff_exists_adj _).mp
    (lt_of_le_of_lt (Nat.zero_le _) h)
  exact hy.1.1.2.1

noncomputable def auxiliaryLine (f : Frame U q n) (ω : Placement n)
    (b : Requests L r → Batch) (e : Requests L r) (_ : Bool) : Line n :=
  through f ω (b e) e.1

omit [NeZero n] in
lemma charge_le {E : Type*} (D A : Finset E) (R : E → Bool → Line n) (l : Line n)
    (h : ∀ e ∈ D, ∀ d, R e d = l → e ∈ A) : charge D R l ≤ A.card := by
  apply card_le_card
  intro e he
  obtain ⟨he, d, hd⟩ := mem_filter.mp he
  exact h e he d hd

omit [NeZero n] in
lemma charge_sigma {W : V → Type*} [∀ x, Fintype (W x)]
    (A : Finset V) (R : (Σ x, W x) → Bool → Line n) (l : Line n)
    (h : ∀ e d, R e d = l → e.1 ∈ A) :
    charge univ R l ≤ ∑ x ∈ A, Fintype.card (W x) := by
  let D := fun x => (univ : Finset (W x))
  have he : (A.sigma D).card = ∑ x ∈ A, Fintype.card (W x) := by
    rw [card_sigma]
    simp [D]
  rw [← he]
  apply charge_le
  intro e _ d hd
  exact mem_sigma.mpr ⟨h e d hd, mem_univ e.2⟩

omit [NeZero n] in
lemma Bounded.auxiliary_charge (h : Bounded f B m μ δ) (hl : Located f L r)
    (hμ : 0 < μ) (ω : Placement n) (b : Requests L r → Batch) (l : Line n) :
    (charge univ (auxiliaryLine f ω b) l : ℝ) ≤ 2258344 * μ * m := by
  let A := univ.image (fun z : Batch × Layer => f.vertex ω z.1 z.2 l.2)
  have ha : A.card ≤ 242 := card_image_le.trans (by simp [Batch, Layer])
  have hs : A ⊆ f.layers := by
    intro x hx
    obtain ⟨⟨j, k⟩, _, rfl⟩ := mem_image.mp hx
    exact f.vertex_mem _ _ _ _
  have hd : charge univ (auxiliaryLine f ω b) l ≤ ∑ x ∈ A, Fintype.card (Excesses L r x) := by
    refine charge_sigma (W := Excesses L r) A (auxiliaryLine f ω b) l ?_
    intro e d hd
    refine mem_image.mpr ⟨(b e, site f e.1), mem_univ _, ?_⟩
    rw [← hd]
    exact through_vertex (hl e) ω (b e)
  have ha' : (A.card : ℝ) ≤ 242 := by exact_mod_cast ha
  calc
    _ ≤ ∑ x ∈ A, (Fintype.card (Excesses L r x) : ℝ) := by exact_mod_cast hd
    _ ≤ ∑ _ ∈ A, (9332 * μ * m) := sum_le_sum (fun x hx => h.at_vertex x (hs hx))
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul]
      have hn : 0 ≤ 9332 * μ * m := mul_nonneg (mul_nonneg (by norm_num) hμ.le)
        (Nat.cast_nonneg _)
      exact (mul_le_mul_of_nonneg_right ha' hn).trans (by apply le_of_eq; ring)

end LinearArboricity.Dense.Template
