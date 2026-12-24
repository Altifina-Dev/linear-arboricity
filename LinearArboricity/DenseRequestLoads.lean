import LinearArboricity.DenseRequests

/-! Initial request loads at each vertex. An ordinary vertex with an
excess is incident with a rerouted edge in the excess color. -/

open scoped Classical
open Finset

namespace LinearArboricity.Dense.Template

universe u

variable {V : Type u} [Fintype V] {U : Finset V} {q m n : ℕ} [NeZero n] {H : SimpleGraph V}
  {F : Fin q → SimpleGraph V} {T I : Fin q → Finset V} {p : Fin q → V → V} {μ δ : ℝ}
  {f : Frame U q n} {ω : Placement n} {P : Finset (Cell n)} {g : Job n → Label n}
  {x : V} {i : Fin q}

noncomputable def required (H : SimpleGraph V) (f : Frame U q n) (T I : Fin q → Finset V)
    (F : Fin q → SimpleGraph V) (ω : Placement n) (g : Job n → Label n) : Fin q → V → ℕ :=
  demand U T I F (internal H f T I F ω g)

omit [NeZero n] in
lemma strip_at_end (H : SimpleGraph V) (f : Frame U q n) (ω : Placement n)
    (e : Job n) (b : Bool) :
    (strips H f ω (original f ω e)).degree (endVertex f ω e b) ≤ 1 := by
  obtain ⟨k, a, he⟩ := strand_exists
    (show endVertex f ω e b ∈ f.layers from f.vertex_mem _ _ _ _) ω (home e.1) e.2.1
  have hh : layer (home e.1) k = e.1 := place_layer he
  have hk : k = 0 ∨ k = 21 := (home_layer _ _).mp (by rw [hh])
  rw [← he, original]
  refine (card_le_card (strips_neighbors H f ω _ _ _ _)).trans (card_image_le.trans ?_)
  rw [positions_card, if_pos hk]

lemma Rerouted.ordinary_excess (hr : Rerouted H f T I F ω m μ δ P g)
    (hx : x ∈ f.layers) (ho : x ∉ special U (U \ f.layers) T I F i)
    (he : 0 < excessAt (strips H f ω) (required H f T I F ω g) x i) :
    ∃ e ∈ jobs H f T I F ω, replacement f ω g e = i ∧ ∃ b, endVertex f ω e b = x := by
  obtain ⟨h, hz⟩ := ordinary_of_nonspecial hx ho
  have hn := not_or.mp (mt mem_union.mpr h)
  have hw : weight (T i) (I i) x = 0 := by simp [weight, hn.1, hn.2]
  rw [excessAt, required, demand, if_pos (f.subset hx), hz, hw] at he
  have hm := hr.matching i x
  have hu := strips_degree H f ω i x
  have hj : 0 < (internal H f T I F ω g i).degree x := by omega
  obtain ⟨y, e, _, hi, b, hb, _⟩ :=
    ((internal H f T I F ω g i).degree_pos_iff_exists_adj x).mp hj
  unfold assignedColor at hi
  split at hi
  · exact ⟨e, ‹_›, hi, b, hb⟩
  · have hs := strip_at_end H f ω e b
    rw [hi, hb] at hs
    omega

omit [NeZero n] [Fintype V] in
lemma fixed_request {k : Layer} {a : Label n} {e : Job n} {b : Bool}
    (h : endVertex f ω e b = f.vertex ω (target k) k a) :
    request ω e b = (some (direction k (target k)), a) := by
  have he : e.1 = k := place_layer h
  rw [← request_vertex, he] at h
  exact Prod.ext (congrArg some (by rw [he])) (f.vertex_inj _ _ _ h)

omit [NeZero n] [Fintype V] in
lemma target_exists (hx : x ∈ f.layers) (ω : Placement n) :
    ∃ k a, f.vertex ω (target k) k a = x := by
  let k := (f.coords ⟨x, hx⟩).1
  let b := (f.coords ⟨x, hx⟩).2
  obtain ⟨a, ha⟩ := (ω (target k, some k)).surjective b
  refine ⟨k, a, ?_⟩
  rw [Frame.vertex, ha]
  exact congrArg Subtype.val (f.coords.symm_apply_apply ⟨x, hx⟩)

lemma Rerouted.request_bound (hr : Rerouted H f T I F ω m μ δ P g)
    (hp : Prepared H U T I p m n μ f F) (hb : Balanced H f T I F m μ ω)
    (hx : x ∈ f.layers) :
    (Fintype.card (Excesses (strips H f ω) (required H f T I F ω g) x) : ℝ)
      ≤ 9332 * μ * m := by
  let N := excessAt (strips H f ω) (required H f T I F ω g) x
  let S := univ.filter fun i => x ∈ special U (U \ f.layers) T I F i
  obtain ⟨k, a, ha⟩ := target_exists hx ω
  let l : Line n := (some (direction k (target k)), a)
  let B := (jobs H f T I F ω).filter fun e => ∃ d, request ω e d = l
  let A := S ∪ B.image (replacement f ω g)
  have he (i) (hi : 0 < N i) : i ∈ A := by
    by_cases h : x ∈ special U (U \ f.layers) T I F i
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _, h⟩)
    obtain ⟨e, he, hc, b, hb⟩ := hr.ordinary_excess hx h hi
    exact mem_union_right _ (mem_image.mpr
      ⟨e, mem_filter.mpr ⟨he, b, fixed_request (hb.trans ha.symm)⟩, hc⟩)
  have hN : Fintype.card (Excesses (strips H f ω) (required H f T I F ω g) x) ≤
      (S.card + B.card) * 2 := by
    simp only [Excesses, Fintype.card_sigma, Fintype.card_fin]
    change ∑ i, N i ≤ _
    rw [← sum_subset (subset_univ A) (show ∀ i ∈ univ, i ∉ A → N i = 0 from
      fun i _ hh => Nat.eq_zero_of_not_pos fun hi => hh (he i hi))]
    have hcard : A.card ≤ S.card + B.card :=
      (card_union_le _ _).trans (Nat.add_le_add_left card_image_le _)
    calc
      _ ≤ ∑ _ ∈ A, 2 := sum_le_sum fun i _ =>
        (Nat.sub_le _ _).trans (strips_degree _ _ _ i x)
      _ = A.card * 2 := by simp
      _ ≤ _ := Nat.mul_le_mul_right _ hcard
  have hh : (S.card : ℝ) ≤ 2 * μ * m := hp.per_vertex x hx
  have hj : (B.card : ℝ) ≤ 4664 * μ * m := hb.job_bound l
  exact le_trans (by exact_mod_cast hN :
    (Fintype.card (Excesses (strips H f ω) (required H f T I F ω g) x) : ℝ)
      ≤ (S.card + (B.card : ℝ)) * 2) (by linarith only [hh, hj])

omit [NeZero n] in
lemma excesses_exterior (hx : x ∉ f.layers) (r : Fin q → V → ℕ)
    (H : SimpleGraph V) (ω : Placement n) :
    Fintype.card (Excesses (strips H f ω) r x) = 0 := by
  simp only [Excesses, Fintype.card_sigma, Fintype.card_fin]
  refine sum_eq_zero fun i _ => ?_
  rw [excessAt, exterior_zero (L := strips H f ω i) (U := f.layers) (G := H)
    (fun _ _ h => h.1.1) hx, Nat.zero_sub]

lemma Rerouted.total_requests (hr : Rerouted H f T I F ω m μ δ P g)
    (hp : Prepared H U T I p m n μ f F) (hb : Balanced H f T I F m μ ω) :
    (Fintype.card (Requests (strips H f ω) (required H f T I F ω g)) : ℝ)
      ≤ 205304 * μ * m ^ 2 := by
  let r := required H f T I F ω g
  let N := fun x => Fintype.card (Excesses (strips H f ω) r x)
  rw [Fintype.card_sigma]
  change ((∑ x, N x : ℕ) : ℝ) ≤ _
  rw [← sum_subset (subset_univ f.layers) (fun _ _ hx => excesses_exterior hx _ _ _), Nat.cast_sum]
  refine (sum_le_sum (fun x hx => hr.request_bound hp hb hx)).trans ?_
  rw [sum_const, f.size, ← hp.width, nsmul_eq_mul]
  push_cast
  apply le_of_eq
  ring

end LinearArboricity.Dense.Template
