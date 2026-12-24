import LinearArboricity.WaitingScoreCheck
import LinearArboricity.TraceGrowth

/-! A trace on any set of cost-two groups suffices. The input may
majorize the absolute side difference, as with two oriented hubs. -/

open Real Finset SimpleGraph
open scoped Classical

namespace LinearArboricity.Terminal.Project
open Payment Fragments Links Scale Body Scores Outlet

universe u

variable {V J W A : Type u} [Fintype W] [Fintype J] [Fintype V] [Fintype A]
    {I : Type*} [Fintype I] {tags : J → W → V → Finset I}
    {T Z : Finset (W × V)} {k d K : ℕ} {j : J} {task : J → Task V k}
    {B : A → ↥T → Finset I} {sample : A → Finset ↥T}
    {place : I → (W × V) × Bool} {f z : I → Bool} {s C q t : ℝ}

structure History (task : J → Task V k) (tags : J → W → V → Finset I)
    (f : I → Bool) (d : ℕ) (s C : ℝ) : Prop where
  scale : 1 ≤ C
  left : ∀ j i v e, e ∈ tags j i v → (f e = true ↔ v ∈ (task j).A)
  right : ∀ j i v e, e ∈ tags j i v → (f e = false ↔ v ∈ (task j).B)
  trace : ∀ j, ∃ (g : W → ℝ) (l : ℕ) (m D : ℝ),
    Payment.Trace g univ 0 l m D ∧ (∀ i, |(diff (bundle tags j i) f:ℝ)| ≤ |g i|) ∧
    (l:ℝ) ≤ C * log d ∧ m ≤ C * log d * baseMass d (task j).J ∧
    ((task j).Small d → D ≤ C * (k * weight d (task j).J / (d * s) + 1)) ∧
    (¬(task j).Small d → D ≤ C * k)

lemma relabel {X Y : Type*} [Fintype X] [Fintype Y] {g : X → ℝ} {a b c : ℝ} {l : ℕ}
    (h : Payment.Trace g univ a l b c) (e : X ≃ Y) (f : Y → ℝ)
    (hf : ∀ i, |f (e i)| ≤ |g i|) : Payment.Trace f univ a l b c := by
  have he : (univ.image e.toEmbedding) = univ :=
    eq_univ_iff_forall.mpr fun i => mem_image.mpr ⟨e.symm i,mem_univ _,e.apply_symm_apply _⟩
  rw [← he]
  exact h.relabel _ _ hf

omit [Fintype A] in
theorem History.charges (h : History task tags f d s C)
    (hd : Transfer.Large K d) (hu : Distinct tags) (hz : Subjects task d q t)
    (hk : Fintype.card W ≤ d) (hk' : Fintype.card W * (2:ℝ) = k)
    (fees : Fees W (prepare tags (isLarge task d) place f) Prod.fst (nominal task d)
      (blockSize d 47) d (activation d) (unit d ^ 90) z)
    (tests : scoreTests (prepare tags (isLarge task d) place f) tags sample B d task f Z z)
    (order : W × Bool ≃ Fin k) (j : J) :
    (retag task tags order z j).Charges d s C := by
  obtain ⟨g,l,m,D,hh,hg,hl,hm,hs,ht⟩ := h.trace j
  let e := (Fintype.equivFin W).symm
  have he : Payment.Trace (parent tags f j e) univ 0 l m D := by
    refine relabel hh e.symm _ fun i => ?_
    simpa only [parent,Equiv.apply_symm_apply] using hg i
  have hw : (d:ℝ) ≤ L2 d ^ 24 * weight d (task j).J := by
    rw [mul_comm]
    exact (div_le_iff₀ (pow_pos hz.large.regular.pos _)).mp
      ((hz.sites j).expander.lower hz.large.regular)
  have hc := retag_matches (h.left j) (h.right j) order z
  exact hc.nominal (w := fun j => weight d (task j).J) hd hu fees le_rfl (activation_error hd)
    hk hk' e he hl hm hs ht h.scale Iff.rfl (fun _ => rfl) (fun _ => hw)
    (fun hj => Passed.side tests hj)

end LinearArboricity.Terminal.Project
