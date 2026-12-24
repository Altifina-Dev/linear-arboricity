import LinearArboricity.DenseArrivals

/-! Simultaneous last switches in two batches, at a common vertex. -/

open scoped Classical
open Finset

namespace LinearArboricity.Dense.Template

universe u

variable {V : Type u} [Fintype V] {U : Finset V} {q m n : ℕ} [NeZero n] {H : SimpleGraph V}
  {F : Fin q → SimpleGraph V} {T I : Fin q → Finset V} {μ : ℝ} {f : Frame U q n}
  {ω : Placement n} {P : Finset (Cell n)} {t u w : ℕ}

noncomputable def targetHalf (l : Layer) (i : Ink n) (a : Label n) : Bool :=
  !(tag (direction l i.1) i.2 a).1

omit [Fintype V] in
lemma opposite_row {l : Layer} {i : Ink n} {a : Label n} {x : V}
    (hx : x ∈ f.halfSet ω i.1 l (targetHalf l i a)) :
    ∃ z, a.1 ≠ z.1 ∧ f.place l (arrive ω l i z) = x := by
  obtain ⟨b, hb, rfl⟩ := mem_image.mp hx
  let z := axis false (some (direction l i.1), b) i.2
  have he : tag (direction l i.1) i.2 z = b := tag_entry _ _ _
  refine ⟨z, (tag_opposite (direction l i.1) i.2 a z).mp ?_, ?_⟩
  · rw [he]
    exact half_mem.mp hb
  · rw [arrive, he]
    rfl

noncomputable def blockedTargets (P : Finset (Cell n)) (t : ℕ) (f : Frame U q n)
    (ω : Placement n) (l : Layer) (i : Ink n) (a : Label n) : Finset V :=
  (avoidSwitch P t i.2 a).image (fun z => f.place l (arrive ω l i z))

omit [Fintype V] in
lemma Capacity.blocked (h : Capacity P t u w) (f : Frame U q n) (ω : Placement n)
    (l : Layer) (i : Ink n) (a : Label n) :
    (blockedTargets P t f ω l i a).card ≤ 5 * (w + 2 * u) :=
  card_image_le.trans (h.switch i.2 a)

theorem Capacity.meet (h : Capacity P t u w) (hb : Balanced H f T I F m μ ω)
    (hs : 50 * (w + 2 * u) < m) (l : Layer) {i i' : Ink n} (hi : i.1 ≠ i'.1)
    (a a' : Label n) :
    ∃ z z', a.1 ≠ z.1 ∧ a'.1 ≠ z'.1 ∧ z ∉ avoidSwitch P t i.2 a ∧
      z' ∉ avoidSwitch P t i'.2 a' ∧ arrive ω l i z = arrive ω l i' z' := by
  let S := blockedTargets P t f ω l i a ∪ blockedTargets P t f ω l i' a'
  let X := f.halfSet ω i.1 l (targetHalf l i a) ∩ f.halfSet ω i'.1 l (targetHalf l i' a')
  have hu : S.card ≤ 5 * (w + 2 * u) + 5 * (w + 2 * u) :=
    (card_union_le _ _).trans (Nat.add_le_add (h.blocked f ω l i a) (h.blocked f ω l i' a'))
  have hx : (m : ℝ) / 5 ≤ X.card := hb.overlap _ _ hi _ _ _
  have hx' : m ≤ 5 * X.card := by
    exact_mod_cast (show (m : ℝ) ≤ 5 * X.card by linarith only [hx])
  obtain ⟨x, hx, hn⟩ := exists_mem_notMem_of_card_lt_card (show S.card < X.card by omega)
  obtain ⟨h₁, h₂⟩ := mem_inter.mp hx
  obtain ⟨z, hz, he⟩ := opposite_row h₁
  obtain ⟨z', hz', he'⟩ := opposite_row h₂
  exact ⟨z, z', hz, hz', fun h => hn (mem_union.mpr (.inl (mem_image.mpr ⟨z, h, he⟩))),
    fun h => hn (mem_union.mpr (.inr (mem_image.mpr ⟨z', h, he'⟩))),
    f.place_inj l (he.trans he'.symm)⟩

end LinearArboricity.Dense.Template
