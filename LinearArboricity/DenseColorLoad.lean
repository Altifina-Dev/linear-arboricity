import LinearArboricity.DenseRequestLoads

/-! Request loads of a color and evenness of its degree in the
multigraph of requests, v44 §5.3. -/

open scoped Classical
open Finset

namespace LinearArboricity.Dense.Template

universe u

variable {V : Type u} [Fintype V] {U : Finset V} {q m n : ℕ} [NeZero n] {H : SimpleGraph V}
  {F : Fin q → SimpleGraph V} {T I : Fin q → Finset V} {p : Fin q → V → V} {μ δ : ℝ}
  {f : Frame U q n} {ω : Placement n} {P : Finset (Cell n)} {g : Job n → Label n}
  {x : V} {i : Fin q}

lemma Prepared.outside_required (hp : Prepared H U T I p m n μ f F)
    (hx : x ∉ f.layers) (ω : Placement n) (g : Job n → Label n) (i : Fin q) :
    required H f T I F ω g i x = 0 := by
  rw [required, demand]
  split
  · have hh := (hp.colored.ready i).filled x (mem_sdiff.mpr ⟨‹_›, hx⟩)
    omega
  · rfl

lemma Rerouted.affected (hr : Rerouted H f T I F ω m μ δ P g)
    (hp : Prepared H U T I p m n μ f F) (j : Batch) (c : Label n)
    (h : (strips H f ω (f.paint ω j c)).degree x ≠
      required H f T I F ω g (f.paint ω j c) x) :
    ∃ a k, (c, a) ∈ P ∧ strand f ω j c a k = x := by
  by_cases hx : x ∈ f.layers
  · obtain ⟨k, a, rfl⟩ := strand_exists hx ω j c
    exact ⟨a, k, of_not_not fun hn => h (hr.unmarked_eq hn j k), rfl⟩
  · refine False.elim (h ?_)
    rw [hp.outside_required hx, exterior_zero (L := strips H f ω _) (U := f.layers) (G := H)
      (fun _ _ h => h.1.1) hx]

lemma Rerouted.request_color_bound (hr : Rerouted H f T I F ω m μ δ P g)
    (hp : Prepared H U T I p m n μ f F)
    (B : Book (strips H f ω) (required H f T I F ω g)) (i : Fin q) :
    ((univ.filter fun z => source z = i ∨ B.dest z = i).card : ℝ) ≤ 176 * δ * m := by
  obtain ⟨j, c, rfl⟩ := paint_exists f ω i
  let i := f.paint ω j c
  let A := univ.filter fun a => (c, a) ∈ P
  let D := (A ×ˢ (univ : Finset Layer)).image (fun z => strand f ω j c z.1 z.2)
  let r := required H f T I F ω g
  let K := strips H f ω
  let counts := fun x => excessAt K r x i + deficitAt K r x i
  have hn (x) (hx : x ∉ D) : counts x = 0 := by
    have he : (K i).degree x = r i x := by
      by_contra he
      obtain ⟨a, k, ha, hk⟩ := hr.affected hp j c he
      exact hx (mem_image.mpr ⟨(a, k), mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _, ha⟩,
        mem_univ _⟩, hk⟩)
    simp [counts, excessAt, deficitAt, he]
  have hm (x) : counts x ≤ 2 := by
    have hh : (K i).degree x ≤ 2 := strips_degree _ _ _ _ _
    have hd : r i x ≤ 2 := by
      unfold r required demand
      split <;> omega
    unfold counts excessAt deficitAt
    omega
  have hc : ∑ x, counts x ≤ A.card * 22 * 2 := by
    rw [← sum_subset (subset_univ D) (fun x _ hx => hn x hx)]
    have hs : D.card ≤ A.card * 22 := by
      refine card_image_le.trans ?_
      simp [Layer]
    refine (sum_le_sum (s := D) (fun x _ => hm x)).trans ?_
    simpa using Nat.mul_le_mul_right 2 hs
  have hs : (A.card : ℝ) ≤ 4 * δ * m := by
    have he := hr.sparse (none, c)
    rw [slice_card] at he
    exact he
  rw [B.incidence]
  change ((∑ x, counts x : ℕ) : ℝ) ≤ _
  exact le_trans (by exact_mod_cast hc : ((∑ x, counts x : ℕ) : ℝ) ≤ A.card * 22 * (2 : ℝ))
    (by linarith only [hs])

theorem Rerouted.requests (hr : Rerouted H f T I F ω m μ δ P g)
    (hp : Prepared H U T I p m n μ f F) (hb : Balanced H f T I F m μ ω) :
    ∃ B : Book (strips H f ω) (required H f T I F ω g),
      (Fintype.card (Requests (strips H f ω) (required H f T I F ω g)) : ℝ)
        ≤ 205304 * μ * m ^ 2 ∧
      (∀ x ∈ f.layers,
        (Fintype.card (Excesses (strips H f ω) (required H f T I F ω g) x) : ℝ)
          ≤ 9332 * μ * m) ∧
      ∀ i, let D := univ.filter fun z => source z = i ∨ B.dest z = i
           D.card % 2 = 0 ∧ (D.card : ℝ) ≤ 176 * δ * m := by
  obtain ⟨B⟩ := book_exists (K := strips H f ω) (r := required H f T I F ω g) (hr.row_sum hp)
  exact ⟨B, hr.total_requests hp hb, fun _ hx => hr.request_bound hp hb hx,
    fun i => ⟨B.even i (hr.column_even hp i), hr.request_color_bound hp B i⟩⟩

end LinearArboricity.Dense.Template
