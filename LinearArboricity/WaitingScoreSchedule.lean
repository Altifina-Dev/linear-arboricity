import LinearArboricity.WaitingScoreForm

/-! Scheduling signed sums of tags. Each test names the expanders
whose tags it reads, using the corresponding fragment cap separately
for each expander. -/

open Real Finset SimpleGraph
open scoped Classical

namespace LinearArboricity.Terminal.Scores
open Fragments TagTest LocalLemma Sampling

universe u

variable {E V J B : Type*} {A W : Type u} [Fintype W] [Fintype V] [Fintype B]
    [Fintype J] [Fintype A] {T : J → B → V → Finset E}
    {S : A → Finset E} {F : A → Finset J} {g : A → E → ℝ}
    {H t b : A → ℝ} {a D N n k K L : ℝ} {name : E → W} {bit : E → Bool}
    {cap : J → ℝ} {j : J} {e : E}

omit [Fintype W] in
lemma cap_sum (h : Law T name k K cap N) (hu : Distinct T)
    {R : Finset E} {Y : Finset J} (hr : ∀ i ∈ R, ∃ j ∈ Y, i ∈ Fragments.tagsAt T j)
    (w : W) : ((R.filter fun i => name i = w).card:ℝ) ≤ ∑ j ∈ Y, cap j := by
  let Z := fun j => (Fragments.tagsAt T j).filter fun i => name i = w
  have hh : R.filter (fun i => name i = w) ⊆ Y.biUnion Z := by
    intro i hi
    obtain ⟨hi,he⟩ := mem_filter.mp hi
    obtain ⟨j,hj,h'⟩ := hr i hi
    exact mem_biUnion.mpr ⟨j,hj,mem_filter.mpr ⟨h',he⟩⟩
  refine le_trans (Nat.cast_le.mpr ((card_le_card hh).trans card_biUnion_le)) ?_
  rw [Nat.cast_sum]
  refine sum_le_sum fun j _ => ?_
  have he := h.each j w
  rw [hu.each name w j] at he
  exact he

omit [Fintype W] in
lemma site (name : E → W) (he : e ∈ Fragments.tagsAt T j) : j ∈ sites T name (name e) := by
  obtain ⟨i,v,hv⟩ := Fragments.mem_tagsAt.mp he
  exact mem_filter.mpr ⟨mem_univ _,i,v,card_pos.mpr ⟨e,mem_filter.mpr ⟨hv,rfl⟩⟩⟩

def OK (S : A → Finset E) (g : A → E → ℝ) (b : A → ℝ) (z : E → Bool) :=
  ∀ i, ¬ b i < |error (S i) (g i) z|

omit [Fintype A] in
theorem OK.split {z : E → Bool} (h : OK S g b z) (i : A) (c : Bool) :
    |(∑ e ∈ (S i).filter fun e => z e = c, g i e) - (∑ e ∈ S i, g i e)/2| ≤ b i := by
  rw [error_child]
  exact le_of_not_gt (h i)

theorem schedule (h : Law T name k K cap N) (hu : Distinct T)
    (bit : E → Bool) (hc : Cost N n L a D)
    (hr : ∀ i, ∀ e ∈ S i, ∃ j ∈ F i, e ∈ Fragments.tagsAt T j)
    (hj : ∀ j, ((univ.filter fun i => j ∈ F i).card : ℝ) ≤ n)
    (hf : ∀ i, ∀ e ∈ S i, |g i e| ≤ 1) (ht : ∀ i, 0 ≤ t i)
    (hh : ∀ i, H i + (t i)^2/8*((∑ j ∈ F i, cap j)*(S i).card) ≤ t i*b i)
    (hH : ∀ i, L ≤ H i)
    (hd : ∀ i, 4*(1 + 2*(S i).card*D) ≤ H i) :
    RootTests (fun _ : W => coin (1/2))
      (fun x => OK S g b (fun e => x (name e) == bit e)) a D := by
  let τ (i) := test (S i) (g i) name bit (H i) (b i) (hf i)
    (sum_nonneg fun j _ => (h.bound j).le) (cap_sum h hu (hr i)) (ht i) (hh i)
  have he : Scheduled τ a D := by
    refine h.schedule hc.size (fun j => univ.filter fun i => j ∈ F i) hj ?_
      hH ?_ hc.total
    · intro w i hw
      obtain ⟨e,he,rfl⟩ := mem_image.mp hw
      obtain ⟨j,hj,hh⟩ := hr i e he
      exact ⟨j,site name hh,mem_filter.mpr ⟨mem_univ _,hj⟩⟩
    · intro i
      have hh : (τ i).read.card ≤ (S i).card := card_image_le
      have := hc.pos
      exact le_trans (by gcongr) (hd i)
  exact he.batch hc.allowance hc.pos

end LinearArboricity.Terminal.Scores
