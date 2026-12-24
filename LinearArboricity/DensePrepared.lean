import LinearArboricity.DenseFinish

/-! Reduction to the corrections in v44 §5 after the edges meeting X have
been colored and the complete-graph template has been constructed. -/

open scoped Classical
open Finset

namespace LinearArboricity.Dense.Template

universe u

variable {V : Type u} [Fintype V] {H : SimpleGraph V} {q m n : ℕ} {U : Finset V}
  {F : Fin q → SimpleGraph V} {T I : Fin q → Finset V} {p : Fin q → V → V} {μ : ℝ}

/-- The input available for labeling, marking and correcting the template.
The permutations can be chosen after the special pairs are known. -/
structure Prepared (H : SimpleGraph V) (U : Finset V) (T I : Fin q → Finset V)
    (p : Fin q → V → V) (m n : ℕ) [NeZero n] (μ : ℝ) (f : Frame U q n)
    (F : Fin q → SimpleGraph V) : Prop where
  width : m = 2 * n
  coprime : Nat.Coprime n 30
  colors : q = 11 * m
  valid : Valid H U T I p
  one : ∀ i, (T i).card = 2
  supports : ∀ i, ((T i ∪ I i).card : ℝ) ≤ μ * m
  load_bound : ∀ v ∈ U, (load T I v : ℝ) ≤ μ * m
  missing : ∀ x ∈ U, (U.card : ℝ) ≤ H.degree x + μ * m
  small : ((U \ f.layers).card : ℝ) ≤ μ * m
  colored : Exceptional H (U \ f.layers) T I p F
  per_color : ∀ i, ((special U (U \ f.layers) T I F i).card : ℝ) ≤ 3 * μ * m
  per_vertex : ∀ v ∈ f.layers,
    ((univ.filter fun i => v ∈ special U (U \ f.layers) T I F i).card : ℝ) ≤ 2 * μ * m
  template : ∀ r : Labels n, Partitions ⊤ (f.forest r) ∧ ∀ i, (f.forest r i).Connected

theorem prepare [NeZero n] (f : Frame U q n) (hw : m = 2 * n) (hc : Nat.Coprime n 30)
    (hq : q = 11 * m) (hv : Valid H U T I p) (ht : ∀ i, (T i).card = 2)
    (hμ : μ ≤ 1) (hex : (U.card : ℝ) ≤ 22 * m + μ * m)
    (hs : ∀ i, ((T i ∪ I i).card : ℝ) ≤ μ * m)
    (hl : ∀ v ∈ U, (load T I v : ℝ) ≤ μ * m)
    (hd : ∀ v ∈ U, (U.card : ℝ) ≤ H.degree v + μ * m) :
    ∃ F, Prepared H U T I p m n μ f F := by
  let X := U \ f.layers
  have hn := NeZero.ne n
  have hm : 0 < m := by omega
  have hx : X ⊆ U := sdiff_subset
  have hsize : X.card + 22 * m = U.card := by rw [hw]; exact f.outside
  have he : (X.card : ℝ) + 22 * m = U.card := by exact_mod_cast hsize
  have he' : (X.card : ℝ) ≤ μ * m := by linarith only [hex, he]
  have hle : μ * m ≤ (m : ℝ) := mul_le_of_le_one_left (Nat.cast_nonneg _) hμ
  have hdeg (x) (hx' : x ∈ X) : 8 * m < H.degree x := by
    have hu : U.card ≤ H.degree x + m := by
      exact_mod_cast (hd x (hx hx')).trans (add_le_add le_rfl hle)
    omega
  obtain ⟨F, hF⟩ := exceptional_coloring hv hx (m := m) (by exact_mod_cast he'.trans hle)
    (by omega) (fun v h => by exact_mod_cast (hl v h).trans hle)
    (fun i => by exact_mod_cast (hs i).trans hle) hdeg
  refine ⟨F, hw, hc, hq, hv, ht, hs, hl, hd, he', hF, ?_, ?_, f.partition hc⟩
  · intro i
    have hh : ((special U X T I F i).card : ℝ) ≤ (T i ∪ I i).card + 2 * (X.card : ℝ) := by
      exact_mod_cast hF.size U i
    change ((special U X T I F i).card : ℝ) ≤ _
    linarith only [hh, hs i, he']
  · intro v h
    have hnot : v ∉ X := fun hh => (mem_sdiff.mp hh).2 h
    have hh : ((univ.filter fun i => v ∈ special U X T I F i).card : ℝ) ≤
        load T I v + (X.card : ℝ) := by exact_mod_cast hF.per_vertex U hnot
    change ((univ.filter fun i => v ∈ special U X T I F i).card : ℝ) ≤ _
    linarith only [hh, hl v (f.subset h), he']

/-- The outstanding corrections on layer edges require both the degree
equations and enough paths to connect each component to a terminal. -/
def LayerAdjustment : Prop :=
  ∃ μ : ℝ, 0 < μ ∧ μ ≤ 1 ∧ ∃ N : ℕ, ∀ {V : Type u} [Fintype V] [Nonempty V]
    {m n q : ℕ} [NeZero n], N ≤ m →
    ∀ {H : SimpleGraph V} {U : Finset V} {T I : Fin q → Finset V}
      {p : Fin q → V → V} {f : Frame U q n} {F : Fin q → SimpleGraph V},
      Prepared H U T I p m n μ f F → ∃ K, Adjusted H U f.layers T I F K

theorem layouts_of_adjustment (h : LayerAdjustment.{u}) : TemplateLayouts.{u} := by
  obtain ⟨μ, hpos, hμ, N, ha⟩ := h
  refine ⟨μ, hpos, N, ?_⟩
  intro V fV nV m hm hp he hc H U q T I p hq hv ht hfit hex hs hl hd
  haveI : NeZero (m / 2) := ⟨by omega⟩
  obtain ⟨f⟩ := frame_exists hp he hq hfit
  obtain ⟨F, hF⟩ := prepare f (by omega : m = 2 * (m / 2)) hc hq hv ht hμ hex hs hl hd
  obtain ⟨K, hK⟩ := ha hm hF
  exact solve_adjusted hv ht hF.colored hK

theorem extension_of_adjustment (h : LayerAdjustment.{u}) : DenseExtension.{u} :=
  extension_of_templates (layouts_of_adjustment h)

end LinearArboricity.Dense.Template
