import LinearArboricity.WaitingScoreColumns
import LinearArboricity.WaitingResultTags

/-! A concrete joint test for all sample scores and all large
side differences at a level of cost two. -/

open Real Finset
open scoped Classical

namespace LinearArboricity.Terminal.Scores
open Fragments TagTest Project Links Scale

universe u

variable {E : Type*} {V J B A : Type u} [Fintype V] [Fintype B]
    [Fintype J] [Fintype A] {T : J → B → V → Finset E}
    {S : Finset (B × V) → A → Finset E} {F : A → Finset J} {g : A → E → ℝ}
    {K d : ℕ} {bigJ : J → Prop} {w : J → ℝ} {f : E → Bool}

noncomputable def sets (T : J → B → V → Finset E) (bigJ : J → Prop)
    (S : Finset (B × V) → A → Finset E) (Z : Finset (B × V)) :
    Id A B bigJ → Finset E :=
  Sum.elim (S Z) (fun u => bundle T u.1.val u.2)

noncomputable def weights (g : A → E → ℝ) (bigJ : J → Prop) (f : E → Bool) :
    Id A B bigJ → E → ℝ := Sum.elim g (fun _ => Project.signed f)

noncomputable def tolerance (d : ℕ) (bigJ : J → Prop) (w : J → ℝ) : Id A B bigJ → ℝ :=
  Sum.elim (fun _ => unit d ^ 90) (fun u => w u.1.val / unit d ^ 125)

noncomputable def rates (d : ℕ) (bigJ : J → Prop) (w : J → ℝ) : Id A B bigJ → ℝ :=
  Sum.elim (fun _ => unit d ^ 20) (fun u => w u.1.val / unit d ^ 251)

noncomputable def scales (d : ℕ) (bigJ : J → Prop) : Id A B bigJ → ℝ :=
  Sum.elim (fun _ => 1/unit d^20) (fun _ => 1/(4*unit d ^ 125))

noncomputable def mixed (h : Transfer.Large K d) (hk : Fintype.card B ≤ d)
    (hrow : ∀ Z i, ((S Z i).card:ℝ) ≤ unit d ^ 102)
    (hr : ∀ Z i, ∀ e ∈ S Z i, ∃ j ∈ F i, e ∈ Fragments.tagsAt T j)
    (hf : ∀ i, ((F i).card:ℝ) ≤ 2*L2 d^24)
    (hj : ∀ j, ((univ.filter fun i => j ∈ F i).card : ℝ) ≤ exp (unit d))
    (hg : ∀ Z i, ∀ e ∈ S Z i, |g i e| ≤ 1)
    (hw : ∀ j, bigJ j → (d:ℝ)^3 ≤ w j)
    (ht : ∀ j, bigJ j → ∀ i, ((bundle T j i).card:ℝ) ≤ 4*w j)
    (f : E → Bool) :
    Budget T bigJ K d (sets T bigJ S) (weights g bigJ f) (tolerance d bigJ w) := by
  let R := sets T bigJ S
  let C := targets (B := B) F bigJ
  let H := rates (A := A) (B := B) d bigJ w
  let t := scales (A := A) (B := B) d bigJ
  let b := tolerance (A := A) (B := B) d bigJ w
  have hh (Z) (i : Id A B bigJ) :
      Row d (R Z i).card (∑ j ∈ C i, lastCap d bigJ j) (b i) (H i) (t i) := by
    rcases i with i|⟨⟨j,hj⟩,i⟩
    · exact small h (Nat.cast_nonneg _) (hrow Z i) (total_cap h hf bigJ i) le_rfl
    · have h' : unit d ^ 300 ≤ w j := by
        rw [show (300:ℕ) = 100*3 by decide,pow_mul,unit_eq]
        exact hw j hj
      simp only [C,targets,Sum.elim_inr,sum_singleton,lastCap,if_pos hj]
      exact large h h' (ht j hj i) le_rfl
  refine ⟨C,H,t,_,_,expense h,?_,columns h hk hj bigJ,?_,
    fun i => (hh ∅ i).nonneg,fun Z i => (hh Z i).tail,
    fun i => (hh ∅ i).lower,fun Z i => (hh Z i).width⟩
  · rintro Z (i|u) e he
    · exact hr Z i e he
    · obtain ⟨v,hv⟩ := bundle_mem.mp he
      exact ⟨_,mem_singleton_self _,Fragments.mem_tagsAt.mpr ⟨_,v,hv⟩⟩
  · rintro Z (i|u) e he
    · exact hg Z i e he
    · change |Project.signed f e| ≤ 1
      cases ht : f e <;> norm_num [Project.signed,Signs.value,ht]

end LinearArboricity.Terminal.Scores
