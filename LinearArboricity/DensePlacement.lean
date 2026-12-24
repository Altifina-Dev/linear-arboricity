import LinearArboricity.DenseLine

/-! A draw permutes the colors inside each batch and the physical labels
inside each layer and batch. Special pairs are already fixed before the draw. -/

open scoped Classical
open Finset

namespace LinearArboricity.Dense.Template

universe u

abbrev Slot := Batch × Option Layer
abbrev Placement (n : ℕ) := Draw Slot (Label n)

variable {V : Type u} {U : Finset V} {q m n : ℕ}

noncomputable def labels (ω : Placement n) : Labels n :=
  fun j k => (ω (j, some k)).symm

noncomputable def Frame.place (f : Frame U q n) (k : Layer) (a : Label n) : V :=
  (f.coords.symm (k, a)).val

lemma Frame.place_mem (f : Frame U q n) (k : Layer) (a : Label n) :
    f.place k a ∈ f.layers := (f.coords.symm (k, a)).property

lemma Frame.place_inj (f : Frame U q n) (k : Layer) : Function.Injective (f.place k) := by
  intro a b he
  exact congrArg Prod.snd (f.coords.symm.injective (Subtype.ext he))

noncomputable def Frame.tone (f : Frame U q n) (j : Batch) (a : Label n) : Fin q :=
  f.inks.symm (j, a)

lemma Frame.tone_inj (f : Frame U q n) (j : Batch) : Function.Injective (f.tone j) := by
  intro a b he
  exact congrArg Prod.snd (f.inks.symm.injective he)

noncomputable def Frame.vertex (f : Frame U q n) (ω : Placement n)
    (j : Batch) (k : Layer) (a : Label n) : V :=
  f.place k (ω (j, some k) a)

noncomputable def Frame.paint (f : Frame U q n) (ω : Placement n)
    (j : Batch) (a : Label n) : Fin q :=
  f.tone j (ω (j, none) a)

lemma Frame.vertex_inj (f : Frame U q n) (ω : Placement n) (j : Batch) (k : Layer) :
    Function.Injective (f.vertex ω j k) :=
  (f.place_inj k).comp (ω (j, some k)).injective

lemma Frame.vertex_mem (f : Frame U q n) (ω : Placement n) (j : Batch) (k : Layer) (a : Label n) :
    f.vertex ω j k a ∈ f.layers := f.place_mem _ _

noncomputable def Frame.placed (f : Frame U q n) (ω : Placement n) : Frame U q n :=
  { f with inks := f.inks.trans {
      toFun := fun a => (a.1, (ω (a.1, none)).symm a.2)
      invFun := fun a => (a.1, ω (a.1, none) a.2)
      left_inv := by rintro ⟨j, a⟩; simp
      right_inv := by rintro ⟨j, a⟩; simp } }

lemma Frame.placed_paint (f : Frame U q n) (ω : Placement n) (j : Batch) (a : Label n) :
    (f.placed ω).inks (f.paint ω j a) = (j, a) :=
  (f.placed ω).inks.apply_symm_apply (j, a)

lemma Frame.placed_vertex (f : Frame U q n) (ω : Placement n) (j : Batch) (k : Layer)
    (a : Label n) :
    relabel (labels ω) j (f.coords ⟨f.vertex ω j k a, f.vertex_mem ω j k a⟩) = (k, a) := by
  change relabel _ _ (f.coords (f.coords.symm _)) = _
  rw [Equiv.apply_symm_apply]
  simp [relabel, labels]

variable [NeZero n]

lemma label_card : Fintype.card (Label n) = 2 * n := by simp [Label, ZMod.card]

noncomputable def half (n : ℕ) [NeZero n] (h : Bool) : Finset (Label n) :=
  univ.filter fun a => a.1 = h

@[simp] lemma half_mem {a : Label n} {h : Bool} : a ∈ half n h ↔ a.1 = h := by simp [half]

lemma half_card (h : Bool) : (half n h).card = n := by
  have he : half n h = univ.image (fun z : ZMod n => (h, z)) := by
    ext ⟨i, x⟩
    simp [half]
    exact eq_comm
  rw [he, card_image_of_injective _ (fun _ _ h => congrArg Prod.snd h), card_univ, ZMod.card]

variable [Fintype V] {H : SimpleGraph V} {F : Fin q → SimpleGraph V}
  {T I : Fin q → Finset V} {p : Fin q → V → V} {μ : ℝ} {f : Frame U q n}

lemma Prepared.absences (hp : Prepared H U T I p m n μ f F)
    (k : Layer) {v : V} (hv : v ∈ f.layers) :
    ((univ.filter fun a => ¬ H.Adj (f.place k a) v).card : ℝ) ≤ μ * m := by
  have hs : H.neighborFinset v ⊆ U := by
    intro w hw
    exact hp.valid.confined ((H.mem_neighborFinset _ _).mp hw).symm
  have hcard : ((U \ H.neighborFinset v).card : ℝ) + H.degree v = U.card := by
    exact_mod_cast card_sdiff_add_card_eq_card hs
  refine le_trans ?_ (show ((U \ H.neighborFinset v).card : ℝ) ≤ μ * m by
    linarith only [hcard, hp.missing v (f.subset hv)])
  norm_cast
  refine card_le_card_of_injOn (f.place k) ?_ (f.place_inj k).injOn
  intro a ha
  exact mem_sdiff.mpr ⟨f.subset (f.place_mem _ _),
    fun he => (mem_filter.mp ha).2 ((H.mem_neighborFinset _ _).mp he).symm⟩

lemma Prepared.rare_color (hp : Prepared H U T I p m n μ f F)
    (j : Batch) {v : V} (hv : v ∈ f.layers) :
    ((univ.filter fun a => v ∈ special U (U \ f.layers) T I F (f.tone j a)).card : ℝ)
      ≤ 2 * μ * m := by
  refine le_trans ?_ (hp.per_vertex v hv)
  norm_cast
  refine card_le_card_of_injOn (f.tone j) ?_ (f.tone_inj j).injOn
  intro a ha
  exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp ha).2⟩

lemma Prepared.rare_vertex (hp : Prepared H U T I p m n μ f F)
    (ω : Placement n) (j : Batch) (k : Layer) (i : Fin q)
    {x : Label n → Label n} (hx : Function.Injective x) :
    ((univ.filter fun a => f.vertex ω j k (x a) ∈ special U (U \ f.layers) T I F i).card : ℝ)
      ≤ 3 * μ * m := by
  refine le_trans ?_ (hp.per_color i)
  norm_cast
  refine card_le_card_of_injOn (fun a => f.vertex ω j k (x a)) ?_
    ((f.vertex_inj ω j k).comp hx).injOn
  intro a ha
  exact (mem_filter.mp ha).2

end LinearArboricity.Dense.Template
