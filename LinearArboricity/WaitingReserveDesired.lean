import LinearArboricity.WaitingReserveWithin

/-! A positive local score gives a prescribed half. The code used
for this half places every returning direction on the tag side. -/

open Real Finset SimpleGraph
open scoped Classical

namespace LinearArboricity.Terminal.Project
open Payment Fragments Links Scale Body Scores Directions

variable {V I : Type*} [Fintype V] [Fintype I] {G : SimpleGraph V} {c : ℕ}
    {loc : I → V} {x : V} {R : Finset V} {B : Finset I}

def Desired (n : Numbering G loc c) (x : V) (R : Finset V) (B : Finset I) (A : Half c) :=
  ∀ y : V → Bool × Half c, y x = (true,A) →
    (∀ v ∈ R, n.side y x v = true) ∧
    (∑ e ∈ B, if n.part y e then (1:ℝ) else -1) = score c B.card R.card

lemma score_image {V I : Type*} [DecidableEq V] {B : Finset I} {g : I → V} {A U : Finset V} {k : ℕ}
    (hi : Set.InjOn g ↑B) (ht : B.image g ⊆ U)
    (h : (∑ v ∈ U, Terminal.points (B.image g) A v).toNat = k) (hk : 0 < k) :
    (∑ e ∈ B, if g e ∈ A then (1:ℝ) else -1) = k := by
  have he : ∑ v ∈ U, Terminal.points (B.image g) A v =
      ∑ e ∈ B, if g e ∈ A then (1:ℤ) else -1 := by
    refine (sum_subset ht
      (fun v _ hv => by simp [Terminal.points,hv])).symm.trans ?_
    rw [sum_image hi]
    refine sum_congr rfl fun e he => ?_
    by_cases hz : g e ∈ A <;> simp [Terminal.points,mem_image_of_mem g he,hz]
  rw [he] at h
  have hh : (∑ e ∈ B, if g e ∈ A then (1:ℤ) else -1) = k := by omega
  exact_mod_cast hh

lemma Numbering.desired (n : Numbering G loc c)
    (hr : R ⊆ G.neighborFinset x) (hb : B ⊆ pile loc x)
    (hp : 0 < score c B.card R.card) :
    ∃ A : Half c, Desired n x R B A := by
  let f v := n.num x (.inl v)
  let g e := n.num x (.inr e)
  have hf : Set.InjOn f ↑R := (n.inl x).mono hr
  have hg : Set.InjOn g ↑B := (n.inr x).mono hb
  have hd : Disjoint (B.image g) (R.image f) := by
    refine disjoint_left.mpr ?_
    intro z hz hz'
    obtain ⟨e,he,rfl⟩ := mem_image.mp hz
    obtain ⟨v,hv,hv'⟩ := mem_image.mp hz'
    exact Sum.inl_ne_inr (n.injective x (inl_mem_disjSum.mpr (hr hv))
      (inr_mem_disjSum.mpr (hb he)) hv')
  have hk : (R.image f).card ≤ c := by rw [card_image_of_injOn hf]; exact (score_pos hp).2
  obtain ⟨A,hA⟩ := Terminal.divide
    (show (univ : Finset (Fin (2*c))).card = 2*c by simp)
    (subset_univ _) (subset_univ _) hd hk
  refine ⟨⟨A,hA.size⟩,?_⟩
  intro y hy
  refine ⟨?_,?_⟩
  · intro v hv
    have hh := hA.returns (mem_image_of_mem f hv)
    simpa [side,hy] using hh
  · have hh := hA.total (subset_univ _)
    rw [card_image_of_injOn hf,card_image_of_injOn hg] at hh
    refine Eq.trans ?_ (score_image hg (subset_univ _) hh hp)
    refine sum_congr rfl fun i hi => ?_
    simp [part,pile_mem.mp (hb hi),hy,g]

end LinearArboricity.Terminal.Project
