import LinearArboricity.WaitingOrdinary
import LinearArboricity.WaitingDirectionBound

/-! The returning-direction bound in §9.3.1 with distinct edge names.
A circuit is a minimal nonempty even set, so a loop is a circuit of
size one and two parallel edges give a circuit of size two. -/

open Finset SimpleGraph Real
open scoped Classical

namespace LinearArboricity.Terminal
open LocalLemma Sampling Directions Sequence Signs Links

namespace Multi

variable {V E : Type*} [Fintype V] {g : Ends E V} {R : Finset E}
    {d r : ℕ} {s : ℝ} {S : Finset V}

def Above (g : Ends E V) (R : Finset E) (t : ℝ) :=
  ∀ C ⊆ R, Circuit g C → t < C.card

omit [Fintype V] in
lemma ordinary_eq {t : ℝ} (h : Above g R t) (ht : (r:ℝ) ≤ t) :
    ordinary g R r = R := by
  refine Subset.antisymm sdiff_subset fun e he => mem_sdiff.mpr ⟨he,?_⟩
  intro hx
  obtain ⟨_,C,hC,hc,hr,_⟩ := mem_filter.mp hx
  exact (h C hC hc).not_ge ((Nat.cast_le.mpr hr).trans ht)

omit [Fintype V] in
lemma simple_girth {t : ℝ} (h : Above g R t) (ht : (r:ℝ) ≤ t) :
    Girth (graph g R) r := by
  have hh := Links.girth g R r
  rwa [ordinary_eq h ht] at hh

omit [Fintype V] in
lemma unique {t : ℝ} (h : Above g R t) (ht : 2 ≤ t) : Set.InjOn (endpoints g) ↑R := by
  have hh := Links.simple (g := g) (R := R) (r := 2) le_rfl
  rwa [ordinary_eq h (by simpa using ht : ((2 : ℕ):ℝ) ≤ t)] at hh

lemma degree_le (g : Ends E V) (R : Finset E) (v : V) :
    (graph g R).degree v ≤ Signs.degree g R v := by
  let L := R.filter fun e => g e false = v
  let T := R.filter fun e => g e true = v
  have hh : (graph g R).neighborFinset v ⊆
      L.image (fun e => g e true) ∪ T.image (fun e => g e false) := by
    intro w hw
    obtain ⟨⟨e,b⟩,he,hv,hw,_⟩ := dart ((mem_neighborFinset _ _ _).mp hw)
    cases b
    · exact mem_union_left _ (mem_image.mpr ⟨e,mem_filter.mpr ⟨he,hv⟩,hw⟩)
    · exact mem_union_right _ (mem_image.mpr ⟨e,mem_filter.mpr ⟨he,hv⟩,hw⟩)
  rw [← card_neighborFinset_eq_degree]
  refine ((card_le_card hh).trans (card_union_le _ _)).trans
    ((Nat.add_le_add card_image_le card_image_le).trans_eq ?_)
  simp only [L,T,card_filter,Signs.degree,Signs.inc,sum_add_distrib]

noncomputable def exits (g : Ends E V) (R : Finset E) (S : Finset V) (s : ℝ) (v : V) :=
  R.filter fun e => ∃ w, endpoints g e = s(v,w) ∧ Returning (graph g R) S ⌊s⌋₊ v w

lemma exit_bound {t : ℝ} (h : Above g R t) (ht : 2 ≤ t) (v : V) :
    (exits g R S s v).card ≤ (directions (graph g R) S ⌊s⌋₊ v).card := by
  let f := endpoints g
  have hu : Set.InjOn f ↑(exits g R S s v) :=
    (unique h ht).mono (by intro e he; exact (mem_filter.mp he).1)
  have he : (exits g R S s v).image f ⊆
      (directions (graph g R) S ⌊s⌋₊ v).image (fun w => s(v,w)) := by
    intro a ha
    obtain ⟨e,he,rfl⟩ := mem_image.mp ha
    obtain ⟨_,w,hw,hh⟩ := mem_filter.mp he
    exact mem_image.mpr ⟨w,mem_filter.mpr ⟨mem_univ _,hh⟩,hw.symm⟩
  exact (card_image_of_injOn hu).symm.trans_le ((card_le_card he).trans card_image_le)

theorem directions_sum (hg : Above g R (100*s*log d)) (hs : 1 ≤ s)
    (hd : 1 ≤ log d) (hS : S.card ≤ d^3) :
    ∑ v ∈ S, (exits g R S s v).card ≤ 4*S.card := by
  have ht : 2 ≤ 100*s*log d := by nlinarith
  refine (sum_le_sum (s := S) (fun v _ => exit_bound hg ht v)).trans
    (directions_bound ?_ hS (Nat.le_floor (by simpa using hs)) hd)
  intro x p hp
  have hh := simple_girth hg (Nat.floor_le (by linarith)) x p hp
  refine lt_of_le_of_lt ?_ ((Nat.floor_lt (by linarith : 0 ≤ 100*s*log d)).mp hh)
  have hp := Nat.floor_le (by linarith : 0 ≤ s)
  gcongr

end Multi
end LinearArboricity.Terminal
