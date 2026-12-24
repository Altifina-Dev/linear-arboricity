import LinearArboricity.WaitingActivation

/-! Simultaneous random divisions satisfying all sample tests and the
activation cap for all prescribed paths. -/

open Finset Real
open scoped Classical

namespace LinearArboricity.Terminal
open LocalLemma Sampling

universe u

variable {V I L : Type u} [Fintype V] [Fintype I] [Fintype L]
    {D : Type*} [Fintype D] [Nonempty D]
    {p a t u H h x C N Q : ℝ} {S : I → Finset V} {s : I → V → ℝ}
    {P : L → Finset V} {z : I → V → D} {B : I → ℝ}

lemma sample_tests (hp : 0 ≤ p) (hp' : p ≤ 1) (ht : 0 ≤ t)
    (hs : ∀ i, ∀ v ∈ S i, 0 ≤ s i v ∧ s i v ≤ a) (z : I → V → D)
    (hh : ∀ i, H + t^2/8*((S i).card * a^2) ≤
      t*(p / Fintype.card D * (∑ v ∈ S i, s i v) - B i))
    (hc : 0 ≤ C) (hrow : ∀ i, 4*(1+2*(S i).card*C) ≤ H)
    (hcol : ∀ v, ((univ.filter fun i => v ∈ S i).card : ℝ) ≤ N) :
    RootTests (fun _ : V => law (D := D) p)
      (fun x => ∀ i, B i ≤ sample (S i) (s i) (z i) x) (N * exp (-H/4)) C := by
  refine RootTests.of_events S (fun i x => sample (S i) (s i) (z i) x < B i)
    (fun _ => H) ?_ (fun i => sample_tail hp hp' (hs i) (z i) ht (hh i)) hc hrow ?_ ?_
  · intro i x y he
    dsimp only
    rw [sample_read (S i) (s i) (z i) x y he]
  · intro v
    exact total_weight v (hcol v) (fun _ => le_rfl)
  · exact fun _ hall i => le_of_not_gt (hall i)

lemma path_tests (hp : 0 ≤ p) (hp' : p ≤ 1) (ht : 0 ≤ t)
    (hh : ∀ i, h^2 + p * exp t * (P i).card ≤ t * u)
    (hc : 0 ≤ C) (hrow : ∀ i, 4*(1+2*(P i).card*C) ≤ h^2)
    (hcol : ∀ v, ((univ.filter fun i => v ∈ P i).card : ℝ) ≤ Q) :
    RootTests (fun _ : V => law (D := D) p)
      (fun x => ∀ i, active (P i) x ≤ u) (Q * exp (-(h^2)/4)) C := by
  refine RootTests.of_events P (fun i x => ¬ active (P i) x ≤ u)
    (fun _ => h^2) ?_ ?_ hc hrow ?_ ?_
  · intro i x y he
    have hh : active (P i) x = active (P i) y :=
      Transfer.hits_read (P i) _ _ (fun j hj => congrArg Prod.fst (he j hj))
    dsimp only
    rw [hh]
  · intro i
    convert active_tail (D := D) (P i) hp hp' ht (hh i) using 1
    congr 1
    funext x
    dsimp only
    by_cases h : active (P i) x ≤ u <;> simp [h]
  · intro v
    exact total_weight v (hcol v) (fun _ => le_rfl)
  · exact fun _ hall i => of_not_not (hall i)

theorem divisions (hp : 0 ≤ p) (hp' : p ≤ 1) (ht : 0 ≤ t) (hx : 0 ≤ x)
    (hs : ∀ i, ∀ v ∈ S i, 0 ≤ s i v ∧ s i v ≤ a) (z : I → V → D)
    (hh : ∀ i, H + t^2/8*((S i).card * a^2) ≤
      t*(p / Fintype.card D * (∑ v ∈ S i, s i v) - B i))
    (hc : 0 ≤ C) (hrow : ∀ i, 4*(1+2*(S i).card*C) ≤ H)
    (hcol : ∀ v, ((univ.filter fun i => v ∈ S i).card : ℝ) ≤ N)
    (hh' : ∀ i, h^2 + p * exp x * (P i).card ≤ x * u)
    (hrow' : ∀ i, 4*(1+2*(P i).card*C) ≤ h^2)
    (hcol' : ∀ v, ((univ.filter fun i => v ∈ P i).card : ℝ) ≤ Q)
    (total : N * exp (-H/4) + Q * exp (-(h^2)/4) ≤ C) :
    ∃ y : V → Bool × D, (∀ i, B i ≤ sample (S i) (s i) (z i) y) ∧
      ∀ i, active (P i) y ≤ u := by
  have a1 := sample_tests hp hp' ht hs z hh hc hrow hcol
  have a2 := path_tests (D := D) hp hp' hx hh' hc hrow' hcol'
  obtain ⟨y, _, h1, h2⟩ := (a1.and a2).choose (fun _ => law_pos hp hp')
    (fun _ => law_sum _) total
  exact ⟨y,h1,h2⟩

end LinearArboricity.Terminal
