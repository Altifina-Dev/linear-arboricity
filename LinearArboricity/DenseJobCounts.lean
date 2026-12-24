import LinearArboricity.DenseErased

/-! Initial marks and loads of erased edges. We avoid a strand even if
the same square entry is marked in another batch. This costs a factor 11. -/

open scoped Classical
open Finset

namespace LinearArboricity.Dense.Template

universe u

variable {V : Type u} [Fintype V] {U : Finset V} {q m n : ℕ} [NeZero n]
  {H : SimpleGraph V} {F : Fin q → SimpleGraph V}
  {T I : Fin q → Finset V} {μ : ℝ} {f : Frame U q n} {ω : Placement n}

noncomputable def forbidden (H : SimpleGraph V) (f : Frame U q n) (T I : Fin q → Finset V)
    (F : Fin q → SimpleGraph V) (ω : Placement n) : Finset (Cell n) :=
  univ.filter fun x => ∃ j, ¬ Clean H f T I F ω j x.1 x.2

lemma clean_of_available {x : Cell n} (hx : x ∉ forbidden H f T I F ω) (j : Batch) :
    Clean H f T I F ω j x.1 x.2 :=
  of_not_not fun h => hx (mem_filter.mpr ⟨mem_univ _, j, h⟩)

lemma Balanced.forbidden_bound (hb : Balanced H f T I F m μ ω) (l : Line n) :
    ((slice (forbidden H f T I F ω) l).card : ℝ) ≤ 2332 * μ * m := by
  let A := fun j => initialMarks H f T I F ω j l
  have hs : (slice (forbidden H f T I F ω) l).card ≤ ∑ j, (A j).card := by
    rw [slice_card]
    refine le_trans (card_le_card ?_) card_biUnion_le
    intro a ha
    obtain ⟨j, hj⟩ := (mem_filter.mp (mem_filter.mp ha).2).2
    exact mem_biUnion.mpr ⟨j, mem_univ _, mem_filter.mpr ⟨mem_univ _, hj⟩⟩
  calc
    _ ≤ ∑ j, ((A j).card : ℝ) := by exact_mod_cast hs
    _ ≤ ∑ _ : Batch, (212 * μ * m) := sum_le_sum (fun j _ => hb.sparse j l)
    _ = _ := by simp [Batch]; ring

lemma Balanced.job_bound (hb : Balanced H f T I F m μ ω) (l : Line n) :
    (charge (jobs H f T I F ω) (request ω) l : ℝ) ≤ 4664 * μ * m := by
  let A := fun k => initialMarks H f T I F ω (home k) (some (side k), (translate ω k).symm l.2)
  let B := (jobs H f T I F ω).filter fun e => ∃ d, request ω e d = l
  have hex (e) (he : e ∈ B) :
      ∃ d, old e d = (translate ω e.1).symm l.2 := by
    obtain ⟨d, hd⟩ := (mem_filter.mp he).2
    exact ⟨d, (translate ω e.1).eq_symm_apply.mpr (congrArg Prod.snd hd)⟩
  have hs : B.card ≤ ∑ k, (A k).card := by
    rw [← card_sigma]
    refine card_le_card_of_injOn (fun e => ⟨e.1, e.2.1⟩) ?_ ?_
    · intro e he
      obtain ⟨d, hd⟩ := hex _ he
      refine mem_sigma.mpr ⟨mem_univ _, ?_⟩
      change e.2.1 ∈ A e.1
      unfold A
      rw [← hd]
      exact (mem_jobs.mp (mem_filter.mp he).1).mark d
    · intro e he g hg heq
      have hk : e.1 = g.1 := congrArg Sigma.fst heq
      have hc : e.2.1 = g.2.1 := congrArg (fun z : Σ _ : Layer, Label n => z.2) heq
      obtain ⟨d, hd⟩ := hex _ he
      obtain ⟨b, hb⟩ := hex _ hg
      exact oriented_unique (mem_jobs.mp (mem_filter.mp he).1).1
        (mem_jobs.mp (mem_filter.mp hg).1).1 hk hc (b := d) (d := b) (by rw [hd, hb, hk])
  change (B.card : ℝ) ≤ _
  calc
    _ ≤ ∑ k, ((A k).card : ℝ) := by exact_mod_cast hs
    _ ≤ ∑ _ : Layer, (212 * μ * m) := sum_le_sum (fun k _ => hb.sparse (home k) _)
    _ = _ := by simp [Layer]; ring

lemma Balanced.total_marks (hb : Balanced H f T I F m μ ω) (hw : m = 2 * n) :
    ((forbidden H f T I F ω).card : ℝ) ≤ 2332 * μ * m ^ 2 := by
  let Q := forbidden H f T I F ω
  have he : Fintype.card (Label n) = m := label_card.trans hw.symm
  calc
    _ = ∑ c, ((slice Q (none, c)).card : ℝ) := by rw [← Nat.cast_sum, slice_sum]
    _ ≤ ∑ _ : Label n, (2332 * μ * m) := sum_le_sum (fun c _ => hb.forbidden_bound _)
    _ = _ := by rw [sum_const, card_univ, he, nsmul_eq_mul]; ring

lemma Balanced.total_jobs (hb : Balanced H f T I F m μ ω) (hw : m = 2 * n) :
    ((jobs H f T I F ω).card : ℝ) ≤ 13992 * μ * m ^ 2 := by
  let B := jobs H f T I F ω
  have he : Fintype.card (Line n) = 3 * m := by
    rw [Fintype.card_prod, label_card, hw, Fintype.card_option, Fintype.card_bool]
  have hs : B.card ≤ ∑ l, charge B (request ω) l := by
    have hh := sum_card_fiberwise_eq_card_filter B univ (fun e => request ω e false)
    rw [filter_true_of_mem (fun _ _ => mem_univ _)] at hh
    rw [← hh]
    exact sum_le_sum fun l _ => card_le_card fun e he =>
      mem_filter.mpr ⟨(mem_filter.mp he).1, false, (mem_filter.mp he).2⟩
  change (B.card : ℝ) ≤ _
  calc
    _ ≤ ∑ l, (charge B (request ω) l : ℝ) := by exact_mod_cast hs
    _ ≤ ∑ _ : Line n, (4664 * μ * m) := sum_le_sum (fun l _ => hb.job_bound l)
    _ = _ := by rw [sum_const, card_univ, he, nsmul_eq_mul]; push_cast; ring

end LinearArboricity.Dense.Template
